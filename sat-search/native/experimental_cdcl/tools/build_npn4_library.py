#!/usr/bin/env python3
"""Offline supplemental witness builder. Never promotes SAT verdicts to lower bounds.
Run against a baseline synsat_synth_cli (without --constructive), or a later CLI
with constructive disabled. Retain the output header and JSONL manifest.
"""
import argparse, concurrent.futures, itertools, json, pathlib, re, subprocess, time

def classes():
    seen=set()
    for f in range(0,65536,2):
        if f in seen: continue
        yield f
        for p in itertools.permutations(range(4)):
            perm=[sum(((r>>i)&1)<<p[i] for i in range(4)) for r in range(16)]
            for phase in range(16):
                g=sum(((f>>(r^phase))&1)<<i for i,r in enumerate(perm))
                seen.add(g^(65535 if g&1 else 0))

def simulate(n, gates, out):
    tt=0
    for r in range(1<<n):
        vals=[r>>i&1 for i in range(n)]
        for op,a,b in gates:
            if not(0<=a<b<len(vals) and op in (2,4,8,14)): raise ValueError('invalid gate')
            vals.append(op>>(vals[a]+2*vals[b])&1)
        if not (0<=out[0]<len(vals) and out[1] in (0,1)): raise ValueError('invalid output')
        tt|=(vals[out[0]]^out[1])<<r
    return tt

def main():
    p=argparse.ArgumentParser();p.add_argument('exe');p.add_argument('--seconds',type=float,default=3);p.add_argument('--workers',type=int,default=4);p.add_argument('--max',type=int,default=10);p.add_argument('--out',default='supplemental_witnesses.hpp');p.add_argument('--manifest',default='supplemental_witnesses.jsonl');a=p.parse_args()
    path=pathlib.Path(__file__).resolve().parent.parent/'enumerated_bounds4.hpp';s=path.read_text();bounds=list(map(int,re.findall(r'\d+',s.split('{{',1)[1].split('}}',1)[0])));assert len(bounds)==32768
    reps=list(classes());assert len(reps)==222,len(reps)
    todo=[f for f in reps if bounds[f>>1]>6];print(f'{len(todo)} of 222 classes need supplemental witnesses',flush=True)
    def solve(f):
        cmd=[a.exe,'--n','4','--tt',hex(f),'--start','0','--max',str(a.max),'--complexity-bounds','--truth-table-ops','--prefix-colex','--blocking-literals','--full-noreapply']
        start=time.monotonic();record={'tt':f,'status':'UNKNOWN'}
        try:
            x=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds);r=json.loads(x.stdout.splitlines()[-1]);record['status']=r['final']
            if r['final']=='SAT':
                assert r['steps']==len(r['gates']) and simulate(4,r['gates'],r['out'])==f
                record.update(gates=r['gates'],out=r['out'],size=r['steps'])
        except subprocess.TimeoutExpired:record['status']='TIMEOUT'
        except Exception as e:record.update(status='ERROR',error=str(e))
        record['seconds']=time.monotonic()-start;return record
    records=[]
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool,open(a.manifest,'w') as m:
        for record in pool.map(solve,todo):
            records.append(record);m.write(json.dumps(record)+'\n');m.flush();print(hex(record['tt']),record['status'],record.get('size',''),flush=True)
    with open(a.out,'w') as h:
        h.write('#pragma once\n#include <vector>\nnamespace synsat { namespace detail {\nstruct SupplementalWitness { unsigned tt; int out; bool inv; std::vector<AigGate> gates; };\ninline const std::vector<SupplementalWitness> supplemental_witnesses{\n')
        for r in records:
            if r['status']!='SAT':continue
            gates=','.join('{'+','.join(map(str,g))+'}' for g in r['gates']);h.write(f'  {{{r["tt"]}, {r["out"][0]}, {str(bool(r["out"][1])).lower()}, {{{gates}}}}},\n')
        h.write('};\n}}\n')
    print(sum(r['status']=='SAT' for r in records),'supplemental witnesses verified',flush=True)
if __name__=='__main__':main()
