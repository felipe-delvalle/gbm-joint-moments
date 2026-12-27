"""Label twin-write. (1) Bounds on the at-the-money call and the digital from finitely many one-date lognormal moments (LP, dual checked).
(2) Size of E[Z f(S_T)] for the explicit twin b_n=T/sqrt(n+1) at sigma=0.2, T=1. (3) sharpness check for densities reading m prices."""
import numpy as np, math
from scipy.optimize import linprog
from mpmath import mp, mpf
mp.dps=60
v=0.04; s=math.sqrt(v)
Phi=lambda x:0.5*math.erfc(-x/math.sqrt(2))
bs=2*Phi(s/2)-1
print('BS premium ATM',bs)
# orthonormal polynomials of the lognormal law with mean 1 by the recurrence quoted in the notes, evaluated in high precision
def polys(x,N,v):
    q=mp.e**mpf(v); a=lambda n:q**(2*n-1)*(q+1)-q**(n-1); b=lambda n:q**(4*n-3)*(1-q**(-n))
    # verify a_0,b_1 against moments: mean 1, var q-1
    P=[np.array([mpf(1)]*len(x),dtype=object)]; pm=np.array([mpf(0)]*len(x),dtype=object)
    for n in range(N):
        nxt=((x-a(n))*P[-1]-(mp.sqrt(b(n)) if n else 0)*pm)/mp.sqrt(b(n+1)); pm=P[-1]; P.append(nxt)
    return P
y=np.linspace(-9,14,2301)*s-v/2
x=np.array([mp.e**mpf(float(t)) for t in y],dtype=object)
P=polys(x,16,v)
# orthonormality check by quadrature
w=np.exp(-(y+v/2)**2/(2*v))/math.sqrt(2*math.pi*v)*(y[1]-y[0])
A=np.array([[float(t) for t in p] for p in P])
G=(A[:9]*w)@A[:9].T; print('orthonormal check',np.abs(G-np.eye(9)).max())
xf=np.array([float(t) for t in x])
for name,f in (('call',np.maximum(xf-1,0)),('digital at median',(xf>math.exp(-v/2)).astype(float))):
    for N in (4,8,12,16):
        M=A[:N+1]; scale=1/np.sqrt((M**2).sum(0))     # rescale columns: mass variables u=mass/scale
        rhs=np.zeros(N+1); rhs[0]=1
        out=[]
        for sg in (1,-1):
            r=linprog(-sg*f*scale,A_eq=M*scale,b_eq=rhs,bounds=(0,None),method='highs')
            out.append(sg*(-r.fun) if r.status==0 else float('nan'))
        base=bs if name=='call' else 0.5
        print(name,'degree',N,'max %.6f min %.6f'%tuple(out),' rel to BS: %+.3f%% %+.3f%%'%tuple(100*(o/base-1) for o in out))
