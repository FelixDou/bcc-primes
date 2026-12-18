"""Independent statement comparison for Lean's canonical 3.1.0 exports.

The roots listed in SPEC are exported first in two different processes.
One imports only Mathlib and definitions. Its whole export must be the
start of the combined export. Finally check expression references for
the four theorems. Proof checking is done separately by the kernels.
"""
from hashlib import sha256
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
SPEC = ["BCC.Target","BCC.Transfer.Estimate","BCC.Counting.family","BCC.LowerBound"]
TARGETS = ["OMA.solution","BCC.exact_target","BCC.squarefree_lower_bound","BCC.band_estimate"]

def record():
    spec=json.loads((BASE/"evidence"/"reference.json").read_text())
    if spec["roots"]!=SPEC:
        raise ValueError("Unexpected specification roots")
    return spec

def compare_prefix(proof, ref=None):
    spec=record()
    n=spec["bytes"]
    with proof.open("rb") as f:
        prefix=f.read(n)
    if len(prefix)!=n or sha256(prefix).hexdigest()!=spec["sha256"]:
        raise ValueError("The proof does not start with the recorded Mathlib-only definitions")
    if ref is not None and ref.read_bytes()!=prefix:
        raise ValueError("Mathlib-only and combined exports differ")
    print("MATCHING SPECIFICATION",n,"bytes SHA256",spec["sha256"],flush=True)

def check_reference(ref):
    spec=record()
    if ref.stat().st_size!=spec["bytes"] or sha256(ref.read_bytes()).hexdigest()!=spec["sha256"]:
        raise ValueError("Mathlib-only export differs from the recorded definitions")
    print("STANDALONE SPECIFICATION OK",spec["bytes"],"bytes SHA256",spec["sha256"],flush=True)

def expressions(path):
    """Return indices used by the canonical leanexport output, not by a pretty printer."""
    allowed=set()
    for name in SPEC+TARGETS:
        parts=name.split(".")
        for k in range(1,len(parts)+1):
            allowed.add(".".join(parts[:k]))
    names={0:""}
    constants={}
    defs={}
    proofs={}
    def unique(table,key,val):
        if key in table and table[key]!=val: raise ValueError("Conflicting record for "+str(key))
        table[key]=val
    with path.open("rb") as f:
        if json.loads(f.readline())["meta"]["format"]["version"]!="3.1.0":
            raise ValueError("Expected the pinned leanexport format")
        # The exporter serializes keys in a fixed order. Only a tiny
        # fraction of records need decoding. Ignore unrelated proof terms.
        for line in f:
            if line.startswith(b'{"in":'):
                e=json.loads(line)
                if "str" not in e: continue
                node=e["str"]
                parent=names.get(node["pre"])
                if parent is None: continue
                name=(parent+"." if parent else "")+node["str"]
                if name in allowed:
                    unique(names,e["in"],name)
            elif line.startswith(b'{"def":'):
                d=json.loads(line)["def"]
                name=names.get(d["name"])
                if name in SPEC:
                    if d["safety"]!="safe" or d["levelParams"]:
                        raise ValueError("Unexpected definition shape: "+name)
                    unique(defs,name,d["value"])
            elif line.startswith(b'{"thm":'):
                t=json.loads(line)["thm"]
                name=names.get(t["name"])
                if name in TARGETS:
                    if t["levelParams"] or "value" not in t:
                        raise ValueError("Unexpected theorem shape: "+name)
                    unique(proofs,name,t["type"])
            elif line.startswith(b'{"const":') and b'"us":[]' in line:
                c=json.loads(line)
                name=names.get(c["const"]["name"])
                if name in ("BCC.Target","BCC.Transfer.Estimate"):
                    unique(constants,name,c["ie"])
    if defs.keys()!=set(SPEC): raise ValueError("Missing definitions")
    return defs,constants,proofs

def compare_export(proof,reference=None):
    compare_prefix(proof,reference)
    defs,consts,proofs=expressions(proof)
    expected={"OMA.solution":defs["BCC.Target"],
              "BCC.exact_target":consts["BCC.Target"],
              "BCC.squarefree_lower_bound":defs["BCC.LowerBound"],
              "BCC.band_estimate":consts["BCC.Transfer.Estimate"]}
    if proofs!=expected:
        raise ValueError("Mismatched theorem types: "+repr((proofs,expected)))
    for name in TARGETS:
        print("THEOREM TYPE MATCH",name,"expression",proofs[name],flush=True)
