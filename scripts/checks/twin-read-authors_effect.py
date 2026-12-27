"""Label twin-write. Size of |E[Z S_T^(c+iy)]| / E[S_T^c], uniformly in y, for the twin b_n = T/sqrt(n+1), sigma=0.2, T=1. This bounds every Mellin inversion, hence the call change."""
import numpy as np
from scipy.special import wofz
def logfac(sig,T,c,y,N=400000):
    n=np.arange(N,dtype=float); l=T*(1/np.sqrt(n+1)-1/np.sqrt(n+2)); r=sig*np.sqrt(l/2); a=(n-c)*r; b=y*r
    sg=np.sign(a); aa=np.abs(a); bb=b*sg
    f=np.exp(-bb**2)-np.exp(-aa**2+2j*aa*bb)*wofz(bb+1j*aa)      # exp(-b^2) erf(|a| - i b sg)
    return np.log10(np.abs(f)).sum()
for sig in (0.2,0.5,1,2,4):
    ys=np.concatenate([np.arange(0,50,2.),np.geomspace(50,1e6,15)])
    L=np.array([logfac(sig,1.,0.5,y) for y in ys]); i=L.argmax()
    print(sig,'largest log10 of the factor over y: %.1f at y=%.0f'%(L[i],ys[i]),' at y=0: %.1f'%L[0],flush=True)
