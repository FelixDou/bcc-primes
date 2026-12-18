"""Enclose the BCC constants by integer arithmetic only (Python >= 3.8).

Every pair (a,b) encloses the value in [a/D,b/D], D = 2^J. Division
rounds outward. The only conversion to fractions is at the end.

For integer s >= 1, both eta(s) and beta(s) are alternating sums of
(d*m+1)^(-s), d=1 or 2. These terms are moments of a probability measure
on [0,1], by integrating x^(d*m) (-log x)^(s-1)/(s-1)! over 0<x<1.
Euler's transformation therefore has differences in [0,1], with tail
at most 2^(-J) after J terms. The total absolute coefficient of the first
J terms, in the original moments, is J/2, so flooring D times each moment
costs at most J/(2D) in the result. For s>=2 use
Z(s) = (1-2^-s)*zeta(s) = (2^s-1)/(2^s-2)*eta(s).
We use beta(1) = pi/4.

A_s and B_s denote sums of p^-s over primes 1 and 3 modulo 4. Euler
products give
 log Z(s)    = sum_{k>=1} (A_{sk} + B_{sk})/k,
 log beta(s) = sum_{k>=1} (A_{sk} + (-1)^k B_{sk})/k.
Use descending s=M,...,2 and solve for A_s,B_s. Omitting sk>M costs at
most sum_{r>M} 4*3^-r = 6*3^(-M-1) per equation, since summing over all
integers >=3 gives the bound 3^-r + 3^(1-r)/(r-1). Apply the analogous
bound for all integers >=5 in the tail of log Cplus. The final identities
are log Cplus = -sum_{s>=2} (2^s-2) A_s/s and
log G(2) = sum_{k>=1} B_{2k}/k, c=sqrt(2*G(2))/pi.

No floating-point operation or special-function library is used here.
"""
from fractions import Fraction
from math import isqrt
from functools import lru_cache

J, M = 720, 350
D = 1 << J
ONE = D,D
ZERO = 0,0

def check(p, msg):
    if not p:
        raise ArithmeticError(msg)

def ceildiv(x, y):
    check(y > 0, "denominator")
    return -((-x)//y)

def widen(x, amount):
    return x[0]-amount, x[1]+amount

def add(x,y):
    return x[0]+y[0], x[1]+y[1]

def sub(x,y):
    return x[0]-y[1], x[1]-y[0]

def scale(x,n,d=1):
    check(n >= 0 and d > 0, "positive rational scaling")
    return x[0]*n//d, ceildiv(x[1]*n,d)

def mul(x,y):
    v=[a*b for a in x for b in y]
    return min(v)//D, ceildiv(max(v),D)

def ratio(x,y):
    check(x[0]>=0 and y[0]>0, "positive ratio")
    return D*x[0]//y[1],ceildiv(D*x[1],y[0])

def root(x):
    return isqrt(x[0]*D),isqrt(x[1]*D)+1

def series(x, exp=False):
    """Bound log(1+x) or exp(x) by the first J/2 powers and a geometric tail."""
    check(J%2==0 and 4*max(map(abs,x)) <= D, "Taylor radius")
    t = ONE
    if exp:
        total = ONE
        for k in range(1,J//2+1):
            t = scale(mul(t,x),1,k)
            total = add(total,t)
    else:
        total = ZERO
        for k in range(1,J//2+1):
            t = mul(t,x)
            total = (add if k%2 else sub)(total,scale(t,1,k))
    # Sum_{k>J/2} (1/4)^k = 1/(3D).
    return widen(total,1)

@lru_cache(None)
def weights():
    # D * coefficient of moment m. Pascal recurrence, then transpose.
    w = [0]*J
    row = [1]
    for j in range(J):
        for m,b in enumerate(row):
            w[m] += b << (J-1-j)
        row = [1]+[a+b for a,b in zip(row,row[1:])]+[1]
    check(sum(w)*2==J*D,"Euler coefficients")
    return [b if m%2==0 else -b for m,b in enumerate(w)]

def alternating(s,d):
    num = 0
    for m,b in enumerate(weights()):
        den = (1+d*m)**s
        if den>D: break     # All further floored moments vanish.
        num += b*(D//den)
    return widen((num//D,ceildiv(num,D)),J//2+1)

@lru_cache(None)
def bounds():
    A,B = [ZERO]*(M+1),[ZERO]*(M+1)
    err = ceildiv(6*D,3**(M+1))
    for s in range(M,1,-1):
        z = scale(alternating(s,1),2**s-1,2**s-2)
        plus = widen(series(sub(z,ONE)),err)
        minus = widen(series(sub(alternating(s,2),ONE)),err)
        for k in range(2,M//s+1):
            a,b = A[k*s],B[k*s]
            plus = sub(plus,scale(add(a,b),1,k))
            minus = sub(minus,scale((add if k%2==0 else sub)(a,b),1,k))
        A[s] = scale(add(plus,minus),1,2)
        B[s] = scale(sub(plus,minus),1,2)
    lc,lg = ZERO,ZERO
    for s in range(2,M+1):
        lc = sub(lc,scale(A[s],2**s-2,s))
    # A_s <= 6*5^-s, including the full geometric tail.
    lc = widen(lc,ceildiv(10*D*2**(M+1),5**(M+1)))
    for k in range(1,M//2+1):
        lg = add(lg,scale(B[2*k],1,k))
    lg = widen(lg,ceildiv(5*D,3**(2*(M//2+1))))
    Cplus = series(lc,exp=True)
    c = ratio(root(scale(series(lg,exp=True),2)),scale(alternating(1,2),4))
    cp = scale(mul(c,Cplus),2)
    check(cp[0]*10**11 > 89817519803*D and cp[1]*10**11 < 89817519804*D,
          "the stated leading digits")
    return tuple((Fraction(a,D),Fraction(b,D)) for a,b in (c,Cplus,cp))

def main():
    # The authors' printed approximations, equations (18) and text before (30).
    finite = (2*Fraction("0.4865198883858909971272456405868234055382")
               *Fraction("0.923061132219503810946175811877"))
    check(finite*10**14//1 == 89817519804157, "published finite product")
    print("Twice the printed c times their finite product begins 0.89817519804157...")
    places=50
    print("Strict decimal enclosures, J=%d, M=%d" % (J,M))
    for label,(a,b) in zip(("c","Cplus","c'"),bounds()):
        lo = (a*10**places).__floor__()
        hi = (b*10**places).__ceil__()
        check(hi == lo+1 and a*10**places>lo and b*10**places<hi,"50 places")
        print(f"0.{lo:0{places}d} < {label} < 0.{hi:0{places}d}")

if __name__ == "__main__":
    main()
