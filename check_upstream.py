#!/usr/bin/env python3
"""Optional byte comparison with original tar archives. No extraction or network requests."""
from hashlib import sha256
from pathlib import Path
import argparse,json,tarfile

root=Path(__file__).resolve().parent
pins=json.loads((root/'evidence'/'archives.json').read_text())

def verify(name, archive):
    expected=pins[name]
    src=root/'deps'/name
    subset={p.relative_to(src).as_posix():sha256(p.read_bytes()).digest()
            for p in src.rglob('*') if p.is_file()}
    count=len(subset)
    print(name,'commit',expected['commit'])
    if sha256(archive.read_bytes()).hexdigest()==expected['archive_sha256']:
        print('Compressed archive hash matches')
    else:
        print('Archive encoding differs. Comparing commit and source bytes.')
    with tarfile.open(archive,'r:*') as data:
        if data.pax_headers.get("comment")!=expected["commit"]:
            raise RuntimeError('Tar metadata does not identify the recorded commit')
        prefix=data.getnames()[0].rstrip('/')+'/'
        if name=='grh':prefix+='grh-compact/'
        for f in data:
            if not f.isfile() or not f.name.startswith(prefix): continue
            key=f.name[len(prefix):]
            if key not in subset: continue
            if sha256(data.extractfile(f).read()).digest()!=subset.pop(key):
                raise RuntimeError('Different file: '+key)
    if subset:raise RuntimeError('Sources missing in archive: '+str(sorted(subset)))
    print('Matched',count,'files, including license notices.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('hughes',type=Path)
    p.add_argument('grh',type=Path)
    args=p.parse_args()
    verify('hughes',args.hughes)
    verify('grh',args.grh)

