"""Numerical checks only. Requires mpmath >= 1.2. Run after count.cpp."""
import csv
from pathlib import Path
import mpmath as mp

def constants(M, precision):
    """A[n], B[n] are prime sums for 1 and 3 mod 4, respectively.
    Compute both from the log of odd zeta and of the Dirichlet beta function.
    Truncation and rounding are checked at two precisions, not certified.
    """
    with mp.workdps(precision):
        A, B = [mp.mpf(0)]*(M+1), [mp.mpf(0)]*(M+1)
        for n in range(M,1,-1):
            plus = mp.log((1-mp.power(2,-n))*mp.zeta(n))
            minus = mp.log(mp.dirichlet(n,[0,1,0,-1]))
            for k in range(2,M//n+1):
                plus -= (A[n*k]+B[n*k])/k
                minus -= (A[n*k]+(-1)**k*B[n*k])/k
            A[n], B[n] = (plus+minus)/2, (plus-minus)/2
        # (1-1/(p-1)^2)=(1-2/p)/(1-1/p)^2
        Cp = mp.exp(-mp.fsum((2**n-2)*A[n]/n for n in range(2,M+1)))
        G2 = mp.exp(mp.fsum(B[2*k]/k for k in range(1,M//2+1)))
        c = mp.sqrt(2*G2)/mp.pi
        return c,Cp,2*c*Cp

def integral(x):
    def antiderivative(t):
        r=mp.sqrt(mp.log(t))
        return 2*mp.sqrt(mp.pi)*mp.erfi(r)-2*t/r
    return antiderivative(x)-antiderivative(2)

def main():
    mp.mp.dps=100
    small=constants(160,145)
    large=constants(218,190)
    print("Euler products by logarithmic prime sums at two truncations")
    for label,s,t in zip(("c","Cplus","2cCplus"),small,large):
        print(label,mp.nstr(t,52)," difference",mp.nstr(abs(s-t),6))
        assert abs(s-t)<mp.mpf("1e-50")
    assert abs(large[0]-mp.mpf("0.4865198883858909971272456405868234055382"))<mp.mpf("1e-40")
    # Compare the high-precision estimates with independent rational enclosures.
    from certify import bounds
    for (lo,hi),value in zip(bounds(), large):
        assert (lo*10**50).__floor__()==int(mp.floor(value*10**50))==(hi*10**50).__floor__()
    print("All three estimates agree with the integer arithmetic through 50 decimal places.")
    a=[2,12,65,388,2708,19969,155369,1250182,10345920,87545946]
    pi=[4,25,168,1229,9592,78498,664579,5761455,50847534,455052511]
    print("x,pi(x),A(x),squarefree shift,A(x)/integral,model,A(x)/model")
    with Path(__file__).with_name('counts.csv').open() as f:
        rows=list(csv.reader(f))[1:]
    assert len(rows)>=10
    for j,row in enumerate(rows):
        x,p,n,s=map(int,row)
        assert x==10**(j+1)
        if j<10: assert p==pi[j] and n==a[j], (x,p,n)
        I=integral(x)
        if j in [0,5,9]:
            assert abs(I-mp.quad(lambda u:mp.exp(u)/u**mp.mpf('1.5'),[mp.log(2),mp.log(x)]))<mp.mpf("1e-75")
        model=large[2]*I
        print(','.join(row+[mp.nstr(v,15) for v in (n/I,model,n/model)]))
    print("All ten BCC counts agree with Jones and Zvonkin, Table 5.")

if __name__ == "__main__":
    main()
