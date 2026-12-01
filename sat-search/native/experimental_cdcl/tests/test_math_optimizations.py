#!/usr/bin/env python3
"""Dependency-free integration checks; pass path to built synsat_synth_cli."""
import json,random,subprocess,sys,time,itertools
exe=sys.argv[1]
count=0

def run(n,tt,opts=(),care=None,maximum=7,start=0):
    global count
    args=[exe,'--n',str(n),'--tt',hex(tt),'--start',str(start),'--max',str(maximum),*opts]
    if care is not None: args+=['--care',hex(care)]
    p=subprocess.run(args,capture_output=True,text=True,timeout=20,check=True)
    rows=[json.loads(x) for x in p.stdout.splitlines()]
    count+=1
    result=rows[-1]
    if result['final']=='SAT':
        assert result['steps']==len(result['gates']),result
        cm=(1<<(1<<n))-1 if care is None else care
        for row in range(1<<n):
            if not(cm>>row&1): continue
            vals=[row>>i&1 for i in range(n)]
            for op,a,b in result['gates']:
                assert 0<=a<b<len(vals) and op in (2,4,8,14),result
                vals.append(op>>(vals[a]|(vals[b]<<1))&1)
            v=result['constant'] if 'constant' in result else vals[result['out'][0]]^result['out'][1]
            assert v==tt>>row&1,(n,tt,care,result)
    return rows

def bound(n,tt,care=None,trust=False,fanout=False):
    global count
    args=[exe,'--n',str(n),'--tt',hex(tt),'--bound-only']
    if care is not None: args+=['--care',hex(care)]
    if trust: args+=['--trust-archived-bounds']
    if fanout: args+=['--fanout-elimination-bound']
    p=subprocess.run(args,capture_output=True,text=True,timeout=20,check=True)
    count+=1
    return json.loads(p.stdout)['lower_bound']

combined=['--complexity-bounds','--cofactor-reader-caps','--reader-subsets','2',
          '--recursive-gate-elimination','--elimination-max-slack','2',
          '--single-reader-constraints','--signed-paths','--essential-input-coverage',
          '--prune-output-canalization','--blocking-literals','--full-noreapply']
# All three-input functions: independent minimum search versus bound and combined.
for tt in range(256):
    baseline=run(3,tt,maximum=6)[-1]
    assert baseline['final']=='SAT',(tt,baseline)
    k=baseline['steps']; assert bound(3,tt)==k,(tt,k)
    opts=combined+(['--truth-table-ops','--prefix-colex'] if tt%2 else ['--cardinality','pairwise'])
    result=run(3,tt,opts,maximum=6)[-1]
    assert result['final']=='SAT' and result['steps']==k,(tt,k,result)
print('All 256 complete three-input functions: baseline, lookup, combined synthesis and witness simulation PASS',flush=True)
rng=random.Random(20261129)
# Partial-care cases with/without row zero: compare exact minimum, not just witness.
for _ in range(80):
    n=rng.choice([2,3]); tt=rng.randrange(1<<(1<<n)); care=rng.randrange(1<<(1<<n))
    base=run(n,tt,care=care,maximum=6)[-1]
    result=run(n,tt,combined+['--fanout-elimination-bound','--truth-table-ops','--prefix-colex','--fence-topology','--filter-fences'],care,6)[-1]
    assert base['final']==result['final']=='SAT' and base['steps']==result['steps'],(n,tt,care,base,result)
    assert bound(n,tt,care)==base['steps']
print('80 partial-care exact comparisons, including fences: PASS',flush=True)
# Random generated small circuits provide independent upper bounds on safe lookup.
for _ in range(120):
    n=rng.choice([4,5,6]); k=rng.randrange(1,7); full=(1<<(1<<n))-1
    vals=[sum(((r>>i)&1)<<r for r in range(1<<n)) for i in range(n)]
    for j in range(k):
        a,b=rng.sample(vals,2); vals.append(rng.choice([a&b,a&~b,~a&b,a|b])&full)
    tt=vals[-1]^(full if rng.randrange(2) else 0)
    care=rng.randrange(full+1) if _%3==0 else full
    old, new = bound(n,tt,care), bound(n,tt,care,fanout=True)
    assert old <= new <= k,(n,k,hex(tt),hex(care),old,new)
    if n==4: assert bound(n,tt,care,True)<=k
print('120 independently generated four-to-six-input upper-bound checks: PASS',flush=True)
# Four-input held-out simple functions, both operator encodings and direct vs fence.
for tt in [0x8000,0x6996,0x8880,0xF880,0xCA00,0xAAAA,0xE8E8,0x0660,0xFEEE,0xA8A8,0xC0C0,0xFAC0]:
    # parity4 has 9 gates: avoid expensive exact search here; verify bound alone.
    if tt==0x6996: assert bound(4,tt)<=9; continue
    base=run(4,tt,maximum=6)[-1]
    result=run(4,tt,combined+['--fanout-elimination-bound','--truth-table-ops','--prefix-colex'],maximum=6)[-1]
    assert result['final']==base['final'] and result.get('steps')==base.get('steps'),(tt,base,result)
print('11 selected four-input baseline/combined comparisons: PASS',flush=True)
tt, care = 0xc315, 0xaa19
assert bound(4,tt,care)==2 and bound(4,tt,care,fanout=True)==4
base=run(4,tt,care=care,maximum=4)[-1]
result=run(4,tt,['--fanout-elimination-bound','--cofactor-reader-caps'],care,4)[-1]
assert base['final']==result['final']=='SAT' and base['steps']==result['steps']==4
print('Partial four-input example: native fanout bound improves from 2 to the exact minimum 4',flush=True)
assert bound(5,0x887939a6)==9
assert bound(5,0x887939a6,trust=True)==10
for trust in (False,True):
    flags=['--trust-archived-bounds'] if trust else ['--complexity-bounds']
    rows=run(5,0x887939a6,flags,maximum=8,start=4)
    assert rows[-1]['final']=='UNSAT_WITHIN_RANGE' and len(rows)==2,rows
print('Five-input target: lower bound 9 without archive, 10 conditional on archive; no SAT queries at k=4..8: PASS',flush=True)
print(f'{count} CLI invocations passed')
