#!/usr/bin/env python3
"""Erdos 1052 H1: reproducible finite audit and conditional bound.
Target: Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.
Parent: https://github.com/lefttosolve2/open-math-agents/pull/54559

This is research, NOT a proof of H1 or a Lean submission.
Run: python -m pip install sympy==1.14.0
     python audit.py

Supplier closure (completeness for a fixed a):
Cancel the dyadic factors from the target balance. Every prime p in T
occurs with multiplicity exactly one on the odd right-hand side, since
q is excluded from T. Thus p is supplied exactly once by the seed
2**a+1 or by the odd part of r+1 for r in T. In the latter case
p <= (r+1)/2 < r. Every backwards supplier path therefore ends at
the seed, so T is exactly the forced closure of seed factors under
odd factors of successors, excluding q. Repetition of any ordinary
prime or excess q valuation is impossible. The dyadic budget is
checked directly. This proves completeness of the fixed-a search,
not completeness over all a.

Conditional single-path bound:
Suppose the supplier forest is a single path p_0,...,p_l, indexed
from a Mersenne leaf toward its root. Set p_0+1=2**m. Write
  p_i+1 = M_i*p_(i-1), M_i=2**s_i*q**e_i >= 2 (i=1,...,l)
  2**a+1 = q**e_* * p_l.
The two-adic budget is m+sum(s_i)=a+1-k, and
e_*+sum(e_i)=j. Expanding the path recurrences gives
  D = 2**(a+1-k)*q**j - (2**a+1)
    = q**e_* * (1+M_l+M_l*M_(l-1)+...+M_l*...*M_1)
    < 2 * q**e_* * product(M_i)
    = 2**(a+2-k-m)*q**j.
For delta=2*q**j-2**k >= 2 and a>=k,
  D=(delta-2**(k-a))*2**(a-k) >= (delta-1)*2**(a-k).
Consequently 2**m < 4*q**j/(delta-1), a uniform bound independent
of a and path length. This only treats a single path with a Mersenne
leaf. It does NOT treat branching or multiple seed roots. No novelty
claim is made; prior work also studies fixed-cofactor prime chains.

The supplied team notes from AlfredMelson and ChristFollower873461
contain known examples, including q=25781083,j=1,k=25,a=37 and
T={3,7,127,1777}. Their branching example is a regression test,
not an original discovery here. Parent already establishes the
dyadic budget and high-Mersenne supplier rule.
"""
from collections import Counter, deque
from functools import lru_cache
from math import gcd, prod
from sympy import factorint

@lru_cache(None)
def certified_factor(n):
    f = {int(p): int(e) for p, e in factorint(n).items()}
    assert prod(p**e for p, e in f.items()) == n
    assert all(certprime(p) for p in f)
    return f

@lru_cache(None)
def certprime(p):
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    f = certified_factor(p-1)
    # Lucas criterion, using recursively certified complete factors of p-1.
    # No witness => fail closed; this is not a probable-prime test.
    return any(pow(b,p-1,p)==1 and
               all(gcd(pow(b,(p-1)//r,p)-1,p)==1 for r in f)
               for b in range(2,min(p,10000)))

def closure(q,j,k,a):
    seen=set()
    exp=0
    todo=deque()
    vals=0
    def supply(n):
        nonlocal exp
        for p,e in certified_factor(n).items():
            if p==2:
                continue
            if p==q:
                exp+=e
                if exp>j:
                    return False
            else:
                if e!=1 or p in seen:
                    return False
                seen.add(p)
                todo.append(p)
        return True
    if not supply(2**a+1):
        return 'collision_or_q_excess',None
    while todo:
        p=todo.popleft()
        n=p+1
        v=(n&-n).bit_length()-1
        vals+=v
        if vals>a+1-k:
            return 'dyadic_excess',None
        if not supply(n>>v):
            return 'collision_or_q_excess',None
    if exp!=j or vals!=a+1-k:
        return 'resource_mismatch',None
    assert (2**a+1)*prod(1+p for p in seen)==2**(a+1-k)*q**j*prod(seen)
    assert all(((p+1)&p) or p<7 or
               any((r+1)%p==0 for r in seen) for p in seen)
    return 'solution',sorted(seen)

CASES = [
    (3,2,4), (5,1,3), (5,2,5), (11,1,4), (3,3,5),
    (13,1,4), (25781083,1,25)
]
EXPECTED = [
    [(5,[11]),(7,[11,43]),(8,[11,43,257])],
    [(6,[7,13])], [(10,[3,7,41])],
    [(5,[3]),(7,[3,43]),(8,[3,43,257])],
    [], [(6,[3,5])], [(37,[3,7,127,1777])]
]
if __name__ == '__main__':
    total=Counter()
    for (q,j,k), expected in zip(CASES,EXPECTED):
        assert certprime(q) and q!=2 and j>=1
        assert q**j<2**k<2*q**j and 2**k*q!=q**j*(q+1)
        stats=Counter()
        solutions=[]
        for a in range(max(5,k),81):
            reason,t=closure(q,j,k,a)
            stats[reason]+=1
            if t is not None:
                solutions.append((a,t))
        assert solutions==expected
        total.update(stats)
        print((q,j,k),dict(stats),solutions)
    assert total==Counter(solution=10,dyadic_excess=17,collision_or_q_excess=485)
    print('TOTAL',dict(total))
