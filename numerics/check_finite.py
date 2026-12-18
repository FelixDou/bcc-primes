"""Check the finite counting identities in Sections 4 and 5, and small counts.

Python 3.9+, standard library only. All comparisons are exact. These are
regression tests for the formulas. The proofs do not use the tests.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import csv

def require(test, data):
    if not test:
        raise AssertionError(data)

def factors(n):
    d = 2
    while d*d <= n:
        while n % d == 0:
            yield d
            n //= d
        d += 1
    if n > 1:
        yield n

def check_counts():
    rows = {}
    with Path(__file__).with_name("counts.csv").open() as src:
        for r in csv.DictReader(src):
            rows[int(r["x"])] = tuple(int(r[col]) for col in ("pi","bcc","squarefree_shift"))
    nprime = nbcc = nsq = 0
    for p in range(2, 100001):
        if next(factors(p)) == p:
            nprime += 1
            fac = list(factors(p+2))
            if all(q%4 == 3 for q in fac):
                nbcc += 1
                nsq += (len(set(fac)) == len(fac))
        if p in rows:
            require(rows[p] == (nprime,nbcc,nsq), (p,nprime,nbcc,nsq,rows[p]))
    print("Trial division through 100000 matches pi, A and the squarefree count at all five cutoffs.")

def check_weights():
    # Distinct primes from four disjoint finite sets, plus an outside
    # prime or an inadmissible factor. The gamma function below is
    # evaluated only from h, the bands and T.
    bands = ((3,7),(11,19),(23,31),(43,47))
    indexes = tuple(range(len(bands)))
    keys = sum(bands,())
    def r(j,h):
        return sum(h % p == 0 for p in bands[j])
    def gamma(t,h):
        if h%2 == 0 or h%5 == 0:
            return Q(0)
        if any(r(j,h) for j in range(max(t)) if j not in t):
            return Q(0)
        return Q(1,prod(1+r(j,h) for j in t))
    choices = [(t,prod(a)) for k in range(1,5) for t in combinations(indexes,k)
               for a in product(*(bands[j] for j in t))]
    tested = exact = strict = 0
    for exps in product(range(3), repeat=len(keys)):
        m0 = prod(p**e for p,e in zip(keys,exps))
        occupied = tuple(i for i in indexes if r(i,m0))
        for extra in (1,59,59**2,2,5):
            m = m0*extra
            good = int(extra not in (2,5))
            weights = [Q(0) for i in range(5)]
            for t,a in choices:
                if m%a:
                    continue
                wt = gamma(t,m//a)
                if wt:
                    require(t == occupied[:len(t)], (m,t))
                    weights[len(t)] += wt
            for k,wt in enumerate(weights[1:],1):
                tested += 1
                require(0 <= wt <= good, (m,k,wt))
                if len(occupied) < k or not good:
                    require(not wt, (m,k,wt))
                    continue
                # Stronger exact identity. In a selected band with s
                # distinct divisors, d of which repeat, the total factor
                # is (s-d)/s + d/(1+s) = 1-d/(s*(s+1)).
                value = Q(1)
                for j in occupied[:k]:
                    s = r(j,m)
                    d = sum(m%(p*p)==0 for p in bands[j])
                    value *= 1-Q(d,s*(s+1))
                require(wt == value, (m,k,value,wt))
                if wt == 1: exact += 1
                else: strict += 1
    print("Band weights:",tested,"cases,",exact,"unit weights,",strict,"strictly between 0 and 1.")
    print("Every positive contribution uses the first k occupied bands. No weight exceeds g(m).")

def check_local():
    # The local sieve factor T_w(m) and the exact reassembly identity.
    allpr = [p for p in range(2,44) if next(factors(p)) == p]
    bound = 10000
    good = [all(p%4 == 3 for p in factors(n)) for n in range(1,bound+1)]
    G = [0]
    for g in good: G.append(G[-1]+int(g))
    tests = 0
    for w in allpr:
        small = [p for p in allpr if p<=w]
        D = prod(Q(p,p-1) for p in small)
        tw = prod(1-Q(1,(p-1)**2) for p in small if p>2)
        def T(m):
            return D*prod(1-Q(1,p-1) for p in small if p>2 and m%p)
        def correction(m):
            return prod(Q(p-1,p-2) for p in small if p>2 and m%p==0)
        for m in range(1,201,2):
            require(T(m) == 2*tw*correction(m), (w,m))
            tests += 1
        primes3 = [p for p in small if p%4==3]
        divisors = [(prod(t),prod(Q(1,p-2) for p in t)) for k in range(len(primes3)+1)
                    for t in combinations(primes3,k)]
        for X in (1,17,123,999,10000):
            lhs = sum(T(n) for n in range(1,X+1) if good[n-1])
            rhs = 2*tw*sum(bd*G[X//d] for d,bd in divisors)
            require(lhs==rhs, (w,X,lhs,rhs))
            tests += 1
        lhs = tw*prod(1+Q(1,p*(p-2)) for p in primes3)
        rhs = prod(1-Q(1,(p-1)**2) for p in small if p%4==1)
        require(lhs==rhs, (w,lhs,rhs))
        tests += 1
    print("Exact local product, divisor expansion and cancellation:",tests,"checks passed.")

if __name__ == "__main__":
    check_counts()
    check_weights()
    check_local()
