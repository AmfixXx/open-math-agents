"""AmfixXx / Rami: exact relaxed-H2 witnesses for PR91651, not actual H2.
All H2 assumptions hold except q | 257**524288+1; the residue condition
q % 7 == 3 and even the quadratic reciprocity filter hold. No reachable
vertex is bad. This is not a solution, a Lean proof, or a novelty claim.

Primality criterion: if n is odd, gcd(n,2D)=1, and x has norm 1 in
(Z/nZ)[sqrt(D)], then modulo each prime l|n its order divides l-1 or l+1
according as D is split or nonsplit. The checks below force exact order
n+1 modulo every l|n, using the complete certified factorization of n+1.
Thus n+1 <= l+1, so l=n and n is prime. No probable-prime test is used.
"""
from math import gcd,isqrt,prod
import json
EXCLUDED={3,5,7,19,31,223,1783}
CASES=[
(0,2,(31,991,1783,4111,7927,7933,8221,16381,16447,19531,32887,61441,63463,75391,126943,156217,228223)),
(1,26,(223,1783,3967,4111,8221,16381,19531,61441,63463,131071,228223,262693)),
]
def smallprime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def factors(m):
    n=m; f={};p=2
    while p*p<=n:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
        p+=1 if p==2 else 2
    if n>1:f[n]=1
    assert prod(p**e for p,e in f.items())==m and all(smallprime(p) for p in f)
    return f
def mul(x,y,D,n):
    a,b=x;c,d=y
    return ((a*c+D*b*d)%n,(a*d+b*c)%n)
def power(x,e,D,n):
    y=(1,0)
    while e:
        if e&1:y=mul(y,x,D,n)
        x=mul(x,x,D,n);e//=2
    return y
def certify(n,f,known):
    D=5; a=4
    assert n>2 and gcd(n,2*D*(a*a-D))==1
    assert all(p in known and e>0 for p,e in f.items())
    assert prod(p**e for p,e in f.items())==n+1
    inv=pow(a*a-D,-1,n);x=((a*a+D)*inv%n,2*a*inv%n)
    assert (x[0]**2-D*x[1]**2)%n==1
    assert power(x,n+1,D,n)==(1,0)
    for p in f:
        u,v=power(x,(n+1)//p,D,n)
        assert gcd(n,gcd(u-1,v))==1
    known.add(n)
def verify_case(j,b,roots):
    M=257**b*prod(roots);d=2**(19-j)
    assert 0<=j<18 and (M-1)%d==0
    k=(M-1)//d; chain=[2**(20-i)*k+1 for i in range(j+1)]
    assert k>=21522 and chain[0]%7==3 and chain[-1]+1==2*M
    assert pow((1+16*k)%257,128,257)==(1 if k%2==0 else 256)
    assert len(roots)>=2 and len(set(roots))==len(roots)
    assert all(p not in (2,257) for p in roots)
    known={2,257,*roots};assert all(smallprime(p) for p in known)
    terminal={2:1,257:b,**{r:1 for r in roots}}
    large={}
    for i in reversed(range(j+1)):
        f=terminal if i==j else {2:1,chain[i+1]:1}
        certify(chain[i],f,known);large[chain[i]]=f
    # Graph closure is exact: every ordinary prime factor of p+1 is included.
    todo=[chain[0]];graph={}
    while todo:
        p=todo.pop()
        if p in graph:continue
        if p not in large:assert smallprime(p)
        f=large[p] if p in large else factors(p+1)
        assert prod(r**e for r,e in f.items())==p+1
        assert p>=651 or p in EXCLUDED
        assert p%3!=2 or p==5
        assert p%5!=4 or p==19
        assert p%7!=6 or p==223
        for r,e in f.items():
            if r not in (2,257):assert e==1 and r<p;todo.append(r)
        graph[p]=f
    eligible=[r for r in roots if r>=651 and r not in EXCLUDED and all(pow(2,e,r)!=1 for e in range(1,j+2))]
    assert eligible and all(r in graph for r in eligible)
    seed_remainder=(pow(257,524288,chain[0])+1)%chain[0]
    assert seed_remainder!=0
    return dict(j=j,k=k,chain=chain,b=b,roots=roots,graph_nodes=len(graph),eligible=eligible,seed_remainder=seed_remainder)

def verify_h1_admissibility():
    # k=a+P*t: r=991 divides 2k+1 exactly once, and the 19 linear
    # forms 2^e*k+1 (2<=e<=20) have no fixed prime divisor.
    a=135496934816100;P=144008910735690;r=991
    ps=[2,3,5,7,11,13,19,257,r]
    assert P==2*3*5*7*11*13*19*257*r*r and 0<a<P
    assert all(smallprime(p) for p in ps)
    assert a%(2*3*5*11*13*19*257)==0 and a%7==4
    assert (2*a+1)%(r*r)==r
    assert all((2**e*a+1)%p!=0 for p in ps for e in range(2,21))
    # For p not dividing P, choose t=-a/P mod p, hence k=0 mod p.
    # This proves admissibility for every prime, not existence of prime tuples.
    S={pow(2,b,273)*pow(257,c,273)%273 for b in range(24) for c in range(24)}
    assert len(S)==24 and r%273 not in S
    assert all(pow(2,e,r)!=1 for e in range(1,20))
    assert smallprime(r) and smallprime(31) and r+1==2**5*31 and 31+1==2**5
    return dict(a=a,P=P,r=r,scope='All finite local nondivisibility sieves are compatible; no primality or seed asserted.')
if __name__=='__main__':
    print(json.dumps({'scope':'Relaxations only; no actual H1/H2 disproof or Lean acceptance.', 'H2':[verify_case(*c) for c in CASES],'H1_CRT':verify_h1_admissibility()},indent=2))
