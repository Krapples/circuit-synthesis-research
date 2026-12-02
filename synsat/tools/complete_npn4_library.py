#!/usr/bin/env python3
"""Fill missing NPN4 witness classes by constructive synthesis, no SAT proof claims.
Uses the prior manifest from build_npn4_library.py; preserves all original records.
The generated library has upper bounds only for sizes above the enumerated bound.
"""
import argparse,concurrent.futures,json,pathlib,subprocess,time
from build_npn4_library import simulate

def main():
    p=argparse.ArgumentParser();p.add_argument('exe');p.add_argument('--manifest',default='supplemental_witnesses.jsonl');p.add_argument('--out',default='supplemental_witnesses.hpp');p.add_argument('--completed-manifest',default='completed_witnesses.jsonl');p.add_argument('--workers',type=int,default=4);p.add_argument('--attempts',type=int,default=50000);a=p.parse_args()
    records=[json.loads(l) for l in pathlib.Path(a.manifest).read_text().splitlines()];missing=[r for r in records if r['status']!='SAT']
    def solve(record):
        f=record['tt'];start=time.monotonic();cmd=[a.exe,'--n','4','--tt',hex(f),'--max','15','--construct-only','--constructive-attempts',str(a.attempts)]
        result=json.loads(subprocess.check_output(cmd,text=True,timeout=20));assert result['final']=='WITNESS' and result['steps']==len(result['gates']) and simulate(4,result['gates'],result['out'])==f
        return {'tt':f,'status':'WITNESS','gates':result['gates'],'out':result['out'],'size':result['steps'],'source':'constructive','method':result['method'],'seconds':time.monotonic()-start}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool: new=list(pool.map(solve,missing))
    merged={r['tt']:dict(r,source='offline-sat-witness') for r in records if r['status']=='SAT'};merged.update({r['tt']:r for r in new})
    assert len(merged)==len(records)
    with open(a.completed_manifest,'w') as m:
        for f,r in sorted(merged.items()):m.write(json.dumps(r)+'\n')
    with open(a.out,'w') as h:
        h.write('#pragma once\n#include <vector>\nnamespace synsat { namespace detail {\nstruct SupplementalWitness { unsigned tt; int out; bool inv; std::vector<AigGate> gates; };\ninline const std::vector<SupplementalWitness> supplemental_witnesses{\n')
        for f,r in sorted(merged.items()):
            gates=','.join('{'+','.join(map(str,g))+'}' for g in r['gates']);h.write(f'  {{{f}, {r["out"][0]}, {str(bool(r["out"][1])).lower()}, {{{gates}}}}},\n')
        h.write('};\n}}\n')
    print(f'Completed {len(new)} classes constructively; {len(merged)} supplemental NPN4 witnesses, all re-simulated.')
if __name__=='__main__':main()
