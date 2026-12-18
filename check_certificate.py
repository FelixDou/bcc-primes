#!/usr/bin/env python3
"""Verify the optional compressed kernel export. Needs Lean 4.35.0 and Python 3.9+.
This path does not need Mathlib or the source build. Run inside the extracted project.
"""
from __future__ import annotations
from pathlib import Path
import argparse, gzip, hashlib, json, tempfile
from verify import BASE, WORK, replay, info, verify_sources, pinned_lean, CHECKERS
from compare_export import SPEC, TARGETS, compare_export

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate",type=Path,help="BCC.ndjson.gz from this proof release")
    opt=ap.add_mutually_exclusive_group()
    opt.add_argument("--all-checkers",action="store_true",help="run all six bundled checkers in sequence")
    opt.add_argument("--checker",choices=CHECKERS,help="select a single checker")
    opt.add_argument("--nanoda-only",action="store_true",help="skip the second, built-in Lean kernel replay")
    opt.add_argument("--paranoid",action="store_true",help="also run leanchecker-paranoid")
    args=ap.parse_args()
    receipt=json.loads((BASE/"evidence"/"certificate.json").read_text())
    if receipt["targets"]!=TARGETS or receipt["specification"]!=SPEC:
        raise ValueError("Different proof roots.")
    env,_=pinned_lean()
    verify_sources()
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="bcc-verify-") as tmp:
        path=Path(tmp)/"proof.ndjson"
        digest=hashlib.sha256()
        length=0
        with gzip.open(args.certificate,"rb") as start,path.open("wb") as end:
            while True:
                block=start.read(2**20)
                if not block: break
                length+=len(block)
                if length>receipt["bytes"]: raise ValueError("Oversize certificate")
                end.write(block)
                digest.update(block)
        if length!=receipt["bytes"] or digest.hexdigest()!=receipt["sha256"]:
            raise ValueError("The file differs from the recorded proof export")
        info("MATCHING CERTIFICATE",length,"bytes",digest.hexdigest())
        compare_export(path)
        tools=["nanoda_bin"]
        if not args.nanoda_only: tools+=["leanchecker"]
        if args.paranoid: tools+=["leanchecker-paranoid"]
        if args.all_checkers: tools=CHECKERS
        if args.checker: tools=[args.checker]
        for tool in tools:replay(env,path,tool)
    info("BCC CERTIFICATE VERIFIED")

if __name__=="__main__":main()

