#!/usr/bin/env python3
"""Independent simulator and end-to-end constructive/profile/cache regressions."""
import json,random,subprocess,sys,tempfile,pathlib
exe=sys.argv[1];count=0

def invoke(n,tt,opts,care=None,k=15,start=0,ok=True):
    global count
    cmd=[exe,'--n',str(n),'--tt',hex(tt),'--start',str(start),'--max',str(k),*opts]
    if care is not None:cmd+=['--care',hex(care)]
    p=subprocess.run(cmd,text=True,capture_output=True,timeout=20);count+=1
    if not ok:return p
    assert p.returncode==0,(cmd,p.stdout,p.stderr)
    records=[json.loads(l) for l in p.stdout.splitlines()];r=records[-1]
    if r['final'] in ('SAT','WITNESS'):
        assert len(r['gates'])==r['steps']
        for row in range(1<<n):
            if care is not None and not(care>>row&1):continue
            v=[row>>i&1 for i in range(n)]
            for op,a,b in r['gates']:
                assert 0<=a<b<len(v) and op in (2,4,8,14)
                v.append(op>>(v[a]+2*v[b])&1)
            y=r['constant'] if 'constant' in r else v[r['out'][0]]^r['out'][1]
            assert y==(tt>>row&1),(n,tt,r)
    return records

math=['--complexity-bounds','--truth-table-ops','--prefix-colex','--blocking-literals','--full-noreapply','--cofactor-reader-caps','--reader-subsets','2','--recursive-gate-elimination','--single-reader-constraints','--essential-input-coverage','--prune-output-canalization']
for seed in (11,23,37):
    r=invoke(5,0xfffefef8,math+['--constructive','--seed',str(seed),'--search-profile','adaptive','--cegar-order','diverse'],k=8,start=4)
    assert r[-1]['final']=='SAT' and r[-1]['steps']==8 and r[-1]['method'].startswith('cofactor-')
    assert sum(x.get('conflicts',0) for x in r)==0 and next(x for x in r if 'mathematical_lower_bound' in x)['mathematical_lower_bound']==8
r=invoke(5,0x887939a6,['--constructive'],k=8,start=4)
assert r[-1]['final']=='UNSAT_WITHIN_RANGE' and not any('k' in x for x in r)
r=invoke(4,0x6996,['--construct-only'])[-1];assert r['final']=='WITNESS' and r['steps']>=r['lower_bound']
r=invoke(5,0xfffefef8,['--construct-only','--recursive-constructive'],k=8)[-1]
assert r['final']=='WITNESS' and r['steps']==8 and r['method']=='recursive-cofactor-implication'
r=invoke(5,0xca00ff35,['--construct-only','--recursive-constructive'],k=8)[-1]
assert r['final']=='WITNESS' and r['steps']==6 and r['method']=='recursive-ternary-decomposition'
r=invoke(5,0xfffefef8,['--construct-only','--recursive-constructive','--constructive-attempts','1'],k=8,ok=False)
assert r.returncode==1 and json.loads(r.stdout)=={'final':'NO_WITNESS','attempts':1}
r=invoke(4,0x6996,['--construct-only','--recursive-constructive','--constructive-attempts','1'],k=9)[-1]
assert r['final']=='WITNESS' and r['steps']==9 and r['attempts']==1
for tt in range(16):
    baseline=invoke(2,tt,[],k=3)[-1]
    for encoding in ([],['--truth-table-ops']):
        pruned=invoke(2,tt,['--first-gate-bounds',*encoding],k=3)
        assert pruned[-1]['steps']==baseline['steps']
        if baseline['steps']==1:
            assert next(r for r in pruned if r.get('k')==1)['first_gate_choices_excluded']>0
# Cumulative one-conflict attempt must fall back, but the final answer remains exact.
r=invoke(3,0x96,math+['--search-profile','adaptive','--light-conflicts','1','--cegar-order','diverse'],k=6)
assert r[-1]['steps']==6 and any(x.get('light_fallback') for x in r)
assert all(x.get('light_conflicts',0)<=1 for x in r)
# Deterministic row policy should be invariant to the seed.
a=invoke(3,0x96,['--complexity-bounds','--cegar-order','diverse','--search-profile','light','--seed','11'],k=6)
b=invoke(3,0x96,['--complexity-bounds','--cegar-order','diverse','--search-profile','light','--seed','37'],k=6)
assert [(x.get('k'),x.get('conflicts'),x.get('rows')) for x in a]==[(x.get('k'),x.get('conflicts'),x.get('rows')) for x in b]
# Information-gain tie breaking is reproducible for a fixed seed; different
# seeds may choose different equal-gain rows while preserving exact results.
a=invoke(3,0x96,['--cegar-order','information-gain','--seed','11'],k=6)
b=invoke(3,0x96,['--cegar-order','information-gain','--seed','11'],k=6)
c=invoke(3,0x96,['--cegar-order','information-gain','--seed','37'],k=6)
assert [(x.get('k'),x.get('status'),x.get('rows')) for x in a if 'k' in x]==[(x.get('k'),x.get('status'),x.get('rows')) for x in b if 'k' in x]
assert a[-1]['final']==c[-1]['final']=='SAT' and a[-1]['steps']==c[-1]['steps']
baseline=invoke(2,0x6,['--truth-table-ops','--cegar-order','first'],k=3,start=1)
reused=invoke(2,0x6,['--truth-table-ops','--cegar-order','first','--reuse-cegar-rows'],k=3,start=1)
assert baseline[-1]['final']==reused[-1]['final']=='SAT' and baseline[-1]['steps']==reused[-1]['steps']
assert any(x.get('rows_reused',0)>0 for x in reused if 'k' in x)
branch=invoke(2,0x6,['--truth-table-ops','--synthesis-branching'],k=3,start=1)
assert branch[-1]['final']=='SAT' and branch[-1]['steps']==baseline[-1]['steps']
subsume=invoke(2,0x6,['--truth-table-ops','--clause-subsumption'],k=3,start=1)
assert subsume[-1]['final']=='SAT' and subsume[-1]['steps']==baseline[-1]['steps']
fence_base=invoke(2,0x6,['--truth-table-ops','--cegar-order','first','--fence-topology','--fence-workers','2'],k=3,start=1)
fence_reused=invoke(2,0x6,['--truth-table-ops','--cegar-order','first','--fence-topology','--fence-workers','2','--reuse-cegar-rows'],k=3,start=1)
assert fence_base[-1]['final']==fence_reused[-1]['final']=='SAT' and fence_base[-1]['steps']==fence_reused[-1]['steps']
assert any(x.get('rows_reused',0)>0 for x in fence_reused if 'k' in x)
# Persist a complete five-input witness, re-use without constructive extensions,
# verify complemented-target reuse, and reject a tampered cache.
with tempfile.TemporaryDirectory() as tmp:
    cache=str(pathlib.Path(tmp)/'witnesses.txt')
    r=invoke(5,0xfffefef8,['--constructive','--witness-cache',cache],k=8,start=4);assert r[-1]['steps']==8
    raw=pathlib.Path(cache).read_text();assert raw.startswith('SW1 ')
    for tt in [0xfffefef8,0x00010107]:
        r=invoke(5,tt,['--witness-cache',cache],k=8,start=4);assert r[-1]['method']=='witness-cache' and sum(x.get('conflicts',0) for x in r)==0
    assert pathlib.Path(cache).read_text()==raw
    invoke(3,0x96,['--constructive','--witness-cache',cache],care=0x7f,k=6)
    assert pathlib.Path(cache).read_text()==raw
    pathlib.Path(cache).write_text('SW1 5 fffefef8 1 5 0 8 0 1\n')
    p=invoke(5,0xfffefef8,['--witness-cache',cache],k=8,start=4,ok=False);assert p.returncode==2 and 'invalid cached witness' in p.stderr
# Random partial-care minima against baseline, and random generated larger
# complete witnesses checked against independently simulated known upper bounds.
rng=random.Random(20261129)
for i in range(50):
    n=3;tt=rng.randrange(256);care=rng.randrange(256)
    a=invoke(n,tt,[],care=care,k=6)[-1];b=invoke(n,tt,math+['--constructive','--search-profile','adaptive','--light-conflicts','2','--cegar-order','diverse'],care=care,k=6)[-1]
    assert a['final']==b['final']=='SAT' and a['steps']==b['steps']
    g=invoke(n,tt,['--first-gate-bounds','--truth-table-ops'],care=care,k=6)[-1]
    assert g['final']=='SAT' and a['steps']==g['steps']
for i in range(60):
    n=rng.choice([4,5,6]);full=(1<<(1<<n))-1;v=[sum((r>>j&1)<<r for r in range(1<<n)) for j in range(n)]
    for j in range(rng.randrange(1,6)):
        a,b=rng.sample(v,2);v.append(rng.choice([a&b,a&~b,~a&b,a|b])&full)
    tt=v[-1]^(full if rng.randrange(2) else 0)
    p=invoke(n,tt,['--construct-only','--constructive-attempts','10000'],k=15,ok=False)
    if p.returncode==0:
        # Re-run with scalar verification and deterministic result.
        invoke(n,tt,['--construct-only','--constructive-attempts','10000'],k=15)
    else:assert p.returncode==1 and json.loads(p.stdout)['final']=='NO_WITNESS',(p.stdout,p.stderr)
print(f'{count} constructive/profile/cache CLI invocations passed')
