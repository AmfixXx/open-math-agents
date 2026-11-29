from collections import deque
from math import gcd

def vp(x,p):
    assert x>0
    v=0
    while x%p==0: x//=p;v+=1
    return v

def demand(n,k,p):return sum(vp(n-i,p) for i in range(k+1))
def carry(n,p):
    # Legendre valuation, independent from digit-based predictions
    a=b=n; b*=2; v=0
    while b:
        a//=p;b//=p;v+=b-2*a
    return v

def lower(r,P,p):
    c=0;z=p
    while z<=P:
        c+=2*(r%z)>=z;z*=p
    return c

def generators(m):
    s=set();x=1%m
    while x not in s:s.add(x);x=2*x%m
    return sorted(s)

def weight(m,b):
    # shortest nonempty walk from 0 to b in residue graph
    g=generators(m);d={x:1 for x in g};Q=deque(g)
    while Q:
        x=Q.popleft()
        for y in g:
            z=(x+y)%m
            if z not in d:d[z]=d[x]+1;Q.append(z)
    return d[b%m]

def witness(m,b,p):
    # Arbitrarily shift all exponents by a multiple of multiplicative order.
    if p!=2:
        ord=1
        while pow(p,ord,m)!=1%m:ord+=1
        return sum(p**(ord*i) for i in range(1,(b%m or m)+1))
    g={};x=1%m;i=0
    while x not in g:g[x]=i;x=2*x%m;i+=1
    order=i;Q=deque([(0,[])]) ; seen=set()
    while Q:
        x,path=Q.popleft()
        for y,e in g.items():
            z=(x+y)%m; path2=path+[e]
            if z==b%m:return sum(2**(e+order*(i+1)) for i,e in enumerate(path2))
            if z not in seen:seen.add(z);Q.append((z,path2))
    raise AssertionError

def min_exp(k,L,p,bonus):
    H=1
    while p**H<=k+L:H+=1
    return H+max([0]+[sum(vp(i,p) for i in range(j,j+k+1))-lower(p**H-j,p**H,p)-bonus for j in range(1,L+1)])

if __name__=='__main__':
    cases=certs=direct=closed=bad=0
    for p in (2,3,5,7,11):
      for E in (1,2,3):
        P=p**E
        if P>300:continue
        for m in range(1,16):
          if gcd(m,p)!=1:continue
          for k in range(min(P-1,8)):
            for r in range(P):
              for b in range(m):
                cases+=1
                if r<=k:
                  # ensure long run of leading zeros and a violated demand
                  t=1
                  while True:
                    s=(b*pow(pow(p,t,m),-1,m))%m or m if m>1 else 1
                    q=p**t*s;n=P*q+r
                    if demand(n,k,p)>carry(n,p):break
                    t+=1
                    assert t<100
                  assert q%m==b;bad+=1
                else:
                  extra=weight(m,b) if p==2 else 0
                  mn=lower(r,P,p)+extra
                  q=witness(m,b,p);n=P*q+r
                  assert q>0 and q%m==b
                  assert carry(n,p)==mn,(p,E,m,r,b,q,mn,carry(n,p))
                  assert demand(n,k,p)==demand(r,k,p);certs+=1
                  # independent finite sampling on progression
                  for q0 in (b or m,b+m,b+7*m):
                    n=P*q0+r
                    assert carry(n,p)>=mn
                    assert demand(n,k,p)==demand(r,k,p);direct+=1
    for p in (2,3,5,7,11,13,17,19):
      for k in range(41):
        for L in range(1,16):
          for bonus in (0,1,2,3):
            E=min_exp(k,L,p,bonus);H=1
            while p**H<=k+L:H+=1
            def good(e):return all(lower(p**e-j,p**e,p)+bonus>=sum(vp(i,p) for i in range(j,j+k+1)) for j in range(1,L+1))
            assert good(E) and (E==H or not good(E-1));closed+=1
    print(dict(cases=cases,exact_min_witnesses=certs,crossing_counterexamples=bad,direct_checks=direct,closed_exponents=closed))
    for k,L in ((19,1),(18,6),(30,10),(50,20)):
      ps=[2,3,5,7,11,13,17,19]; m=1
      for p in ps[1:]:m*=p**min_exp(k,L,p,0)
      print('k,L',k,L,'universal E2',min_exp(k,L,2,0),'eventual no coprime bonus E2',min_exp(k,L,2,1),'odd factor digits',len(str(m)))
