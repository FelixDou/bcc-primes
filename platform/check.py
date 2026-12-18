"""Compare the two submitted files with the full proof, then close the reduction."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
sys.path.insert(0, str(root))
import verify

def require(test, message):
    if not test:
        raise ValueError(message)

def fragment(text, left, right):
    return text[text.index(left):text.index(right, text.index(left))]

def rename(text):
    changes = [('Finset.prod_le_prod ', 'Finset.prod_le_prod₀ '),
               ('if_pos ', 'ite_eq_left '), ('if_neg ', 'ite_eq_right ')]
    for old, new in changes:
        text = text.replace(old, new)
    return text

def compare(src):
    record = json.loads((here / 'submission.json').read_text())
    for path, sha in record['sha256'].items():
        require(verify.digest(src / path) == sha, 'Submitted file differs: ' + path)
    up = (src / 'reductions/arxiv-2401.00270.R2.lean').read_text()
    h3 = (src / 'proofs/arxiv-2401.00270.R2.H3.lean').read_text()
    project = (root / 'src/R2.lean').read_text()
    copy = (here / 'PortedReduction.lean').read_text()
    local_band = (root / 'src/BCCBand.lean').read_text()
    ns = 'OMA.R_arxiv_2401_00270_R2'
    name = 'namespace ' + ns
    spec = json.loads((root / 'evidence/target.json').read_text())
    ref = 'type_of% @' + spec['name']
    require(up.count(ref) == 1 and ('→ ' + ref) in up, 'Expected a single target reference')
    original = up[up.index(name):].strip()
    ported = rename(original).replace('→ ' + ref, '→\n    ' + spec['proposition'])
    require(ported == project[project.index(name):].strip(), 'Unexpected change inside the reduction')
    require(ported.replace(ns, 'BCC.Platform') in copy, 'Reduction differs in PortedReduction.lean')
    require(rename(fragment(h3, 'namespace BCC.Band', 'end BCC.Band')) ==
            fragment(local_band, 'namespace BCC.Band', 'end BCC.Band'),
            'H3 band argument differs')
    require(h3.strip().endswith('theorem OMA.solution : ' + ns + '.H3 := BCC.Band.h3'),
            'Wrong step proof')
    inputs = fragment(up, 'def H1 : Prop', '/-- Requiring each coordinate')
    require(all(inputs in f for f in (project, copy)), 'Changed statement of an input')
    print('SUBMITTED FILE HASHES MATCH')
    print('H1, H2 AND H3 DEFINITIONS MATCH BYTE FOR BYTE')
    print('REDUCTION AND BAND ARGUMENT MATCH AFTER DOCUMENTED RENAMINGS', flush=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checkout', type=Path, default=root / 'lts', help='Read the submitted files from a PR checkout')
    ap.add_argument('--sources', action='store_true', help='Compare text without invoking Lean')
    args = ap.parse_args()
    verify.verify_sources()
    compare(args.checkout)
    if args.sources:
        return
    objects = verify.WORK / 'objects'
    require((objects / 'BCCInfinitude.olean').is_file(), 'Run python3 -B verify.py --jobs 4 first')
    env, _ = verify.environment(objects)
    work = verify.WORK / 'platform'
    work.mkdir(exist_ok=True)
    standalone = env.copy()
    standalone['LEAN_PATH'] = os.pathsep.join(env['LEAN_PATH'].split(os.pathsep)[1:])
    subprocess.run(['lean', '-j2', '-o', str(work / 'PortedReduction.olean'), 'PortedReduction.lean'],
                   env=standalone, cwd=here, check=True)
    env['LEAN_PATH'] = str(work) + os.pathsep + env['LEAN_PATH']
    out = subprocess.run(['lean', '-j2', 'Check.lean'], env=env, cwd=here,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(out.stdout)
    out.check_returncode()
    require(out.stdout.count('HYPOTHESIS MATCH BY RFL') == 3, 'Missing expression checks')
    for n in ('matches1','matches2','matches3','proof1','proof2','proof3','result'):
        require('BCC.Platform.' + n + ' uses ' in out.stdout, 'Missing axiom check')
    print('ALL THREE INPUTS AND INFINITUDE CHECKED IN LEAN 4.35.0')

if __name__ == '__main__':
    main()
