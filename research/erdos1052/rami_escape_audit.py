#!/usr/bin/env python3
"""Finite exact audit of graph bad/escape in proposed PR91651. Not a proof of H1/H2."""
from array import array
from math import isqrt, gcd
from collections import Counter
from json import dumps
N=2_000_000
excluded={3,5,7,19,31,223,1783}
spf=array('I',range(N+2))
for p in range(2,isqrt(N+1)+1):
    if spf[p]==p:
        for v in range(p*p,N+2,p):
            if spf[v]==v: spf[v]=p

def factors(x):
    f={}
    while x>1:
        p=spf[x]; e=0
        while x%p==0: x//=p; e+=1
        f[p]=e
    return f

def children(x): return [p for p in factors(x+1) if p not in (2,257)]
def bad(x):
    return ((x<651 and x not in excluded) or (x%3==2 and x!=5) or
            (x%5==4 and x!=19) or (x%7==6 and x!=223) or
            any(p not in (2,257) and e>=2 for p,e in factors(x+1).items()))

def group():
    # all residues of 2^b*257^a; iterate multiplication until closure
    assert gcd(2,273)==gcd(257,273)==1
    S={1}; todo=[1]
    while todo:
        x=todo.pop()
        for y in (2*x%273,257*x%273):
            if y not in S: S.add(y); todo.append(y)
    return S
S=group()
safe=bytearray(N+1); primes=0; safe_list=[]; h1=[]; h2={j:[] for j in range(18)}
for p in range(3,N+1,2):
    if spf[p]!=p: continue
    primes+=1
    cs=children(p)
    assert all(3<=q<p for q in cs)
    if bad(p) or not all(safe[q] for q in cs): continue
    safe[p]=1; safe_list.append(p)
    if p<651 or p in excluded: continue
    powers=[]; x=1
    for e in range(1,20):
        x=2*x%p
        if x==1: powers.append(e)
    if p%273 not in S and not powers: h1.append(p)
    for j in h2:
        if all(e>j+1 for e in powers): h2[j].append(p)

def certificate(root):
    pending=[root]; seen=set(); cert={}
    while pending:
        p=pending.pop()
        if p in seen: continue
        seen.add(p)
        assert spf[p]==p and not bad(p) and safe[p]
        f=factors(p+1); cert[p]=f
        pending.extend(children(p))
    # independent verification of every node's primality by trial division, full factorization, bad and closure
    for p,f in cert.items():
        assert all(p%d for d in range(2,isqrt(p)+1))
        prod=1
        for q,e in f.items():
            assert all(q%d for d in range(2,isqrt(q)+1))
            prod*=q**e
            if q not in (2,257): assert q in cert and e==1
        assert prod==p+1
        assert (p>=651 or p in excluded) and (p%3!=2 or p==5) and (p%5!=4 or p==19) and (p%7!=6 or p==223)
    return {"root":root,"root_mod_273":root%273,"powers_2_mod_root":[pow(2,e,root) for e in range(1,20)],"nodes":cert}
result={"bound":N,"odd_primes_checked":primes,"safe_count":len(safe_list),"first_safe_primes":safe_list[:30],"group_size":len(S),"group_residues":sorted(S),"h1_local_candidates_count":len(h1),"h1_first":h1[:10],"h2_counts_by_j":{j:len(v) for j,v in h2.items()},"h2_first_by_j":{j:v[:3] for j,v in h2.items()},"certificates":[certificate(p) for p in sorted(set(h1[:3]+h2[0][:1]+h2[17][:1]))],"scope":"Only local eligibility and no escape; no seed, chain, divisibility or full H1/H2 counterexample."}
print(dumps(result,indent=2))
