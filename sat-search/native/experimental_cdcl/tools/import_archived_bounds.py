#!/usr/bin/env python3
"""Import corroborated contiguous UNSAT prefixes from the supplied historical screen.
These are solver verdicts, NOT checked proofs. Never enabled by default.
"""
import sys, json, collections, zipfile, pathlib, hashlib
p=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2])
if p.suffix=='.zip':
    with zipfile.ZipFile(p) as z:
        name=next(x for x in z.namelist() if x.endswith('/screen_npn4_clean.jsonl'))
        raw=z.read(name)
else: raw=p.read_bytes()
rows=collections.defaultdict(list)
for line in raw.splitlines():
    r=json.loads(line)
    if r.get('n')!=4 or r.get('partial') or not r.get('tool','').startswith('percy-'): continue
    if r.get('start')!=3: continue
    k=3
    for budget,status,*_ in r.get('budgets',[]):
        if budget!=k or status!='UNSAT': break
        k+=1
    rows[int(r['name'].split('-')[-1],16)].append((k,r['tool'],r.get('size') if r.get('verified') else None))
entries=[]
for tt,rs in sorted(rows.items()):
    # second highest independent backend (not just two encodings of same backend)
    by={}
    for k,tool,size in rs: by[tool.split('-')[-1]]=max(k,by.get(tool.split('-')[-1],3))
    b=sorted(by.values(),reverse=True)[1] if len(by)>1 else 3
    sizes=[s for _,_,s in rs if s is not None]
    if sizes and b>min(sizes): raise ValueError(f'conflicting data for {tt:04x}')
    if b>3: entries.append((tt,b))
with out.open('w') as f:
    f.write('// Generated from historical Percy UNSAT prefixes; NOT proof checked.\n// SHA256 of JSONL: '+hashlib.sha256(raw).hexdigest()+'\n#pragma once\n#include <array>\n#include <cstdint>\nnamespace synsat { namespace detail {\nstruct ArchivedBound { std::uint16_t tt; int lower; };\ninline constexpr std::array<ArchivedBound, '+str(len(entries))+'> archived_bounds{{\n')
    for tt,b in entries: f.write(f'  {{0x{tt:04x}, {b}}},\n')
    f.write('}};\n}}\n')
print(len(entries), 'corroborated representatives; 0679:',dict(entries).get(0x679))
