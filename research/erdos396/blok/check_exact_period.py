#!/usr/bin/env python3
"""Exact arithmetic checks for EXACT_SMALL_PRIME_PERIOD.md.
No formal Lean proof. Standard library only.
"""
from math import prod
from random import Random

def primes(B):
    return [p for p in range(2,B+1) if all(p%d for d in range(2,int(p**0.5)+1))]

def vp(n,p):
    assert n>0
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def vp_fac(n,p):
    v=0
    while n:
        n//=p
        v+=n
    return v

def demand(p,k,j):
    return vp_fac(j+k,p)-vp_fac(j-1,p)

def carries(p,j,E):
    x=1
    v=0
    for _ in range(E):
        x*=p
        v+=(2*((-j)%x)>=x)
    return v

def exponent(p,k,L):
    E=0
    x=1
    while x<=k+L:
        E+=1
        x*=p
    while any(carries(p,j,E)<demand(p,k,j) for j in range(1,L+1)):
        E+=1
    return E

def v_central_binom(p,n):
    v=0
    power=p
    while power<=2*n:
        v+=(2*n)//power-2*(n//power)
        power*=p
    return v

def v_window(p,N,j,k):
    return sum(vp(N-a,p) for a in range(j,j+k+1))

def check_prime(p,k,L):
    E=exponent(p,k,L)
    assert p**E>k+L
    for j in range(1,L+1):
        N=p**E
        assert v_window(p,N,j,k)==demand(p,k,j)
        assert v_central_binom(p,N-j)==carries(p,j,E)
        assert v_central_binom(p,N-j)>=demand(p,k,j)
    if E and p**(E-1)>k+L:
        assert any(carries(p,j,E-1)<demand(p,k,j)
                   for j in range(1,L+1))
        assert any(v_central_binom(p,p**(E-1)-j)<v_window(p,p**(E-1),j,k)
                   for j in range(1,L+1))
    return E

def main():
    triples=0
    minimality=0
    for k in range(17):
        for L in range(1,11):
            for p in primes(19):
                E=check_prime(p,k,L)
                triples+=1
                minimality+=int(E>0 and p**(E-1)>k+L)
                for t in (1,2,3,7):
                    N=p**E*t
                    for j in range(1,L+1):
                        assert v_window(p,N,j,k)==demand(p,k,j)
                        assert v_central_binom(p,N-j)>=demand(p,k,j)
    rng=Random(39620261129)
    composite_checks=0
    for _ in range(2500):
        k=rng.randint(0,27)
        L=rng.randint(1,13)
        B=rng.choice([3,5,7,11,13,17,19,23])
        P=primes(B)
        M=prod(p**exponent(p,k,L) for p in P)
        N=M*rng.randint(1,20)
        for p in P:
            for j in range(1,L+1):
                assert N>j+k
                assert v_window(p,N,j,k)==demand(p,k,j)
                assert v_central_binom(p,N-j)>=demand(p,k,j)
                composite_checks+=1
    print("Triples:",triples,"E-1 witnesses:",minimality,
          "composite checks:",composite_checks)
    for k,L,B in ((18,6,19),(19,1,19),(19,6,19)):
        vec=[exponent(p,k,L) for p in primes(B)]
        M=prod(p**e for p,e in zip(primes(B),vec))
        print(f"k={k} L={L} B={B} M={M} exponents={vec}")

if __name__=="__main__":
    main()
