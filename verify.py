#!/usr/bin/env python3
"""Bounded, resumable source build for the BCC proof. Python 3.9+, no third-party modules.
Run lake exe cache get first to obtain the pinned Mathlib. See README.md.
"""
from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
import argparse, json, os, re, subprocess as sp, time

BASE = Path(__file__).resolve().parent
WORK = BASE / ".verification"
LOG = WORK / "log"
SOURCES = ("src","deps/hughes/src","deps/hughes/vendor/bv_goldbach","deps/grh/src")
AUTO = ["-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3"]
FLAGS = {SOURCES[1]:AUTO, SOURCES[3]:AUTO + ["--tstack=400000","-DmaxHeartbeats=4000000",
                                              "-Dpp.unicode.fun=true"]}
from compare_export import SPEC, TARGETS, compare_export, check_reference
IMPS = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?([^\s-]+)",re.M)
def info(*args):
    print(*args, flush=True)

def digest(path):
    d = sha256()
    with open(path,"rb") as f:
        for buf in iter(lambda:f.read(1048576),b""):
            d.update(buf)
    return d.hexdigest()

def verify_sources():
    checks = BASE/"SOURCE_SHA256"
    for line in checks.read_text().splitlines():
        ref, name = line.split("  ",1)
        if digest(BASE/name)!=ref: raise ValueError("Source differs: "+name)
    original=json.loads((BASE/"evidence/target.json").read_text())["proposition"]
    if ("theorem OMA.solution : "+original+" :=") not in (BASE/"src/BCCInfinitude.lean").read_text():
        raise ValueError("Goal does not match pinned target.")
    if ("def BCC.Target : Prop :=\n  "+original) not in (BASE/"src/BCCTarget.lean").read_text():
        raise ValueError("Independent goal does not match.")
    for n in ("BCCTarget","BCCTransferStatement"):
        if IMPS.findall((BASE/"src"/(n+".lean")).read_text())!=["Mathlib"]:
            raise ValueError("Expected only Mathlib in "+n)
    if IMPS.findall((BASE/"Challenge.lean").read_text())!=["BCCTarget","BCCTransferStatement"]:
        raise ValueError("Unexpected imports for the specification")
    info("SOURCE HASHES AND PINNED PROPOSITION MATCH")

def discover():
    files={}
    for where in SOURCES:
        root=BASE/where
        for p in sorted(root.rglob("*.lean")):
            name=".".join(p.relative_to(root).with_suffix("").parts)
            if name in files: raise ValueError("Duplicate module "+name)
            files[name]=(p,where)
    deps={}
    order=[]
    ext={"Mathlib","Init","Std","Lean","Aesop","Qq","Batteries","ProofWidgets","ImportGraph",
         "LeanSearchClient","Plausible","Lake"}
    def visit(n):
        if n in deps: return
        if n not in files:
            if n.split(".")[0] not in ext: raise ValueError("Missing module: "+n)
            return
        imps = IMPS.findall(files[n][0].read_text())
        deps[n]=set(imps).intersection(files)
        for nxt in imps: visit(nxt)
        order.append(n)
    visit("BCCQuantitative")
    if len(order)!=len(files): raise ValueError("Unexpected modules: "+str(files.keys()-deps.keys()))
    return files,deps,order

def pinned_lean():
    env=os.environ.copy()
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    version=sp.check_output(["lean","--version"],text=True,env=env,cwd=BASE).strip()
    if "version 4.35.0," not in version or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError("Use the pinned Lean v4.35.0 toolchain")
    # The export and validation tools ship in Lean's bin directory.
    # Elan installations need not provide a separate shim for each of them.
    prefix=sp.check_output(["lean","--print-prefix"],text=True,env=env,cwd=BASE).strip()
    env["PATH"]=str(Path(prefix)/"bin")+os.pathsep+env.get("PATH","")
    env["LEAN_NUM_THREADS"]="2"
    info(version)
    return env, version

def environment(objects):
    os.chdir(BASE)
    env,version=pinned_lean()
    config=json.loads((BASE/"lake-manifest.json").read_text())
    paths=[str(objects)]
    for pkg in reversed(config["packages"]):
        p=BASE/".lake/packages"/pkg["name"]
        if not p.is_dir():
            raise ValueError("Missing dependency "+pkg["name"]+". Run lake exe cache get first.")
        if (p/".git").exists():
            rev=sp.check_output(["git","rev-parse","HEAD"],cwd=p,text=True).strip()
            if rev!=pkg["rev"]:raise ValueError("Unexpected package revision: "+pkg["name"])
        paths.append(str(p/".lake/build/lib/lean"))
    if not (BASE/".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").exists():
        raise ValueError("Missing Mathlib.olean. Run lake exe cache get first.")
    env["LEAN_PATH"]=os.pathsep.join(paths)
    return env, version

def compile_all(objects,env,version,jobs):
    files,deps,order=discover()
    LOG.mkdir(parents=True,exist_ok=True)
    objects.mkdir(parents=True,exist_ok=True)
    key=version+digest(BASE/"lake-manifest.json")
    hashes={}
    for n in order:
        p,where=files[n]
        parts=[key,n,digest(p),repr(FLAGS.get(where,[]))]+[hashes[x] for x in sorted(deps[n])]
        hashes[n]=sha256("\n".join(parts).encode()).hexdigest()
    def build(n):
        p,where=files[n]
        out=objects.joinpath(*n.split(".")).with_suffix(".olean")
        stamp=LOG/(n+".sha256")
        log=LOG/(n+".log")
        out.parent.mkdir(parents=True,exist_ok=True)
        if stamp.exists() and out.exists() and stamp.read_text()==hashes[n]+" "+digest(out):
            return "cached",0
        start=time.monotonic()
        args=["lean","-j2","-R",".","-o",str(out)]+FLAGS.get(where,[])+[str(p.relative_to(BASE/where))]
        with log.open("w") as f:
            ret=sp.run(args,cwd=BASE/where,env=env,stdout=f,stderr=sp.STDOUT)
        if ret.returncode!=0 or not out.exists():
            raise RuntimeError("Build failed: "+n+"\n"+log.read_text()[-3000:])
        stamp.write_text(hashes[n]+" "+digest(out))
        return "checked",time.monotonic()-start
    info("Checking",len(order),"Lean modules with at most",jobs,"concurrent processes")
    start=time.monotonic()
    done=set()
    todo=set(order)
    active={}
    checked=0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or active:
            # A smaller worker limit can be set during the build without restarting.
            setting=WORK/"workers"
            limit=min(jobs,max(1,int(setting.read_text().strip() or jobs))) if setting.is_file() else jobs
            for n in order:
                if len(active)>=limit: break
                if n in todo and deps[n]<=done:
                    active[pool.submit(build,n)]=n
                    todo.remove(n)
            if not active: raise ValueError("Unresolved dependency cycle")
            for task in wait(active,return_when=FIRST_COMPLETED).done:
                n=active.pop(task)
                status,sec=task.result()
                done.add(n)
                if status=="checked": checked+=1
                if status!="cached" or len(done)%100==0:
                    info(time.strftime("%H:%M:%S"),len(done),"/",len(order),n,status,round(sec,1))
    info("BUILD OK",len(done),"modules,",checked,"compiled,",len(done)-checked,"reused,",
         round(time.monotonic()-start,1),"seconds")

def captured(cmd,env,log,stdin=None):
    with log.open("w") as f:
        ret=sp.run(cmd,env=env,stdin=stdin,stdout=f,stderr=sp.STDOUT,cwd=BASE)
    text=log.read_text()
    if ret.returncode:
        raise RuntimeError(str(cmd[0])+" failed:\n"+text[-3000:])
    return text

def specification(env):
    # Construct an isolated search path with Mathlib but with none of the
    # compiled BCC or analytical-library artifacts.
    dest=WORK/"reference"
    dest.mkdir(exist_ok=True)
    isolated=env.copy()
    packages=env["LEAN_PATH"].split(os.pathsep)[1:]
    isolated["LEAN_PATH"]=os.pathsep.join([str(dest)]+packages)
    for name,root in [("BCCTarget","src"),("BCCTransferStatement","src"),("Challenge",".")]:
        src=str(Path(root)/(name+".lean"))
        captured(["lean","-j2","-R",root,"-o",str(dest/(name+".olean")),src],
                 isolated,dest/(name+".log"))
    ref=dest/"statements.ndjson"
    with ref.open("wb") as f:
        sp.run(["leanexport","Challenge","--"]+SPEC,cwd=BASE,env=isolated,stdout=f,check=True)
    check_reference(ref)
    return ref

def audit(env):
    log=WORK/"audit.log"
    out=captured(["lean","-j2","-R",".","-o",str(WORK/"Audit.olean"),"Audit.lean"],env,log)
    if "EXACT TARGET MATCH" not in out or "EXACT QUANTITATIVE MATCH" not in out:
        raise ValueError(out)
    info(out)
    info("LEAN TYPE AND AXIOM CHECKS PASSED")

def export(env):
    p=WORK/"BCC.ndjson"
    e=env.copy()
    e["LEAN_PATH"]=str(WORK)+os.pathsep+env["LEAN_PATH"]
    with p.open("wb") as f:
        sp.run(["leanexport","Audit","--"]+SPEC+TARGETS,cwd=BASE,env=e,stdout=f,check=True)
    info("EXPORT",p.stat().st_size,"bytes SHA256",digest(p))
    return p

CHECKERS=["con-ron","con-leche","nanoda_bin","leanchecker","leanchecker-paranoid","lean4lean"]

def replay(env,p,tool):
    if tool not in CHECKERS: raise ValueError(tool)
    info("Checking exported declarations with",tool)
    started=time.monotonic()
    log=WORK/(tool+".log")
    if tool=="nanoda_bin":
        with p.open("rb") as f:
            text=captured([tool,"nanoda.json"],env,log,stdin=f)
        if not re.search(r"Checked \d+ declarations with no errors",text):
            raise ValueError(text[:1200])
    elif tool in ("con-leche","con-ron"):
        text=captured([tool,"--verified","--jobs=4",str(p)],env,log)
        if not re.search(r"accepted \d+ declarations \(--verified\)",text):
            raise ValueError(text[-1000:])
    elif tool=="lean4lean":
        text=captured([tool,"--import",str(p)],env,log)
        if not re.search(r"checked \d+ declarations",text):
            raise ValueError(text[-1000:])
    else:
        text=captured([tool,"--from-export",str(p)],env,log)
        if "accepts the solution" not in text: raise ValueError(text)
    info(text)
    info("REPLAY OK",tool,round(time.monotonic()-started,1),"seconds")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs",type=int,default=2,choices=range(1,9),help="maximum parallel Lean processes")
    ap.add_argument("--from-lake",action="store_true",help="use a completed lake build instead of the bounded builder")
    ap.add_argument("--replay",action="store_true",help="replay the exported closure in Nanoda and Lean")
    ap.add_argument("--paranoid",action="store_true",help="also replay in leanchecker-paranoid")
    ap.add_argument("--all-checkers",action="store_true",help="run all six bundled export checkers in sequence")
    ap.add_argument("--sources",action="store_true",help="validate sources and import list, then stop")
    ap.add_argument("--statements",action="store_true",help="build only the independent Mathlib specification and check its digest")
    args=ap.parse_args()
    verify_sources()
    if args.sources:
        info("MODULE CLOSURE",len(discover()[2]))
        return
    WORK.mkdir(exist_ok=True)
    objects=(BASE/".lake/build/lib/lean") if args.from_lake else WORK/"objects"
    env,version=environment(objects)
    ref=specification(env)
    if args.statements: return
    if not args.from_lake:
        compile_all(objects,env,version,args.jobs)
    audit(env)
    if args.replay or args.paranoid or args.all_checkers:
        p=export(env)
        compare_export(p,ref)
        chosen=CHECKERS if args.all_checkers else ["nanoda_bin","leanchecker"]+(["leanchecker-paranoid"] if args.paranoid else [])
        for t in chosen:
            replay(env,p,t)
        info("EXPORT REPLAY PASSED")
    info("BCC VERIFICATION COMPLETE")

if __name__=="__main__":
    main()

