"""Label twin-write. Range of the at-the-money call and of the median digital over all laws with the lognormal moments, sigma sqrt T = 0.2.
Canonical quadratures: Jacobi matrix of size N with the last diagonal entry shifted; N -> infinity."""
import numpy as np, math
from scipy.linalg import eigh_tridiagonal
v=0.04; s=math.sqrt(v); q=math.exp(v); Phi=lambda x:0.5*math.erfc(-x/math.sqrt(2)); bs=2*Phi(s/2)-1
def jac(N):
    n=np.arange(N,dtype=float); a=q**(2*n-1)*(q+1)-q**(n-1); k=np.arange(1,N,dtype=float); b=q**(4*k-3)*(1-q**(-k)); return a,np.sqrt(b)
for N in (100,200,300):
    a,b=jac(N); best=[-9,9]; band=0; mom=0; j=np.arange(4)
    # shift the last entry so that a prescribed point x0 is a node: a' = x0 - b^2 p_{N-2}(x0)/p_{N-1}(x0) (continued fraction)
    x0s=np.exp(np.linspace(-0.12,0.12,1201))
    for x0 in x0s:
        r=x0-a[0]
        for i in range(1,N-1): r=x0-a[i]-b[i-1]**2/r
        aa=a.copy(); aa[-1]=x0-b[-1]**2/r
        w,V=eigh_tridiagonal(aa,b,select='a') if N<=100 or x0==x0s[0] or True else None
        p=V[0]**2; c=float(p@np.maximum(w-1,0)); best=[max(best[0],c),min(best[1],c)]
        mom=max(mom,abs(p@w-1),abs(p@w**2-q),abs(p@w**3/q**3-1))
        if abs(math.log(x0)+v/2)<1.01e-4: band=max(band,p[np.argmin(abs(w-x0))])
    print(N,'call change %+.3f%% %+.3f%%'%tuple(100*(c/bs-1) for c in best),' band at the median %.4f'%band,' moment check %.1e'%mom,flush=True)
    if N==100: import time
