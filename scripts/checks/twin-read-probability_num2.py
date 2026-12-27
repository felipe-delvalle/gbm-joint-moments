# label twin-read-probability
import numpy as np, math, mpmath as mp, random
from scipy.special import wofz
# (1) max over u of log10 |F(1/2+iu)|
def L(y,sig=0.2,T=1.,c=.5,N=300000):
    n=np.arange(N,dtype=float); l=T*(1/np.sqrt(n+1)-1/np.sqrt(n+2)); r=sig*np.sqrt(l/2); a=(n-c)*r;b=y*r;sg=np.sign(a);aa=abs(a);bb=b*sg
    f=np.exp(-bb**2)-np.exp(-aa**2+2j*aa*bb)*wofz(bb+1j*aa)
    return np.log10(abs(f)).sum()
ys=np.r_[0,np.geomspace(1,1e9,90)]
v=np.array([L(y) for y in ys]); print('max log10',v.max(),'at',ys[v.argmax()],'end',v[-1])
# (2) one-date bands by canonical quadrature in high precision: Hankel/Chebyshev from moments (independent of the quoted recurrence)
mp.mp.dps=400
s2=mp.mpf('0.04'); q=mp.e**s2; N=60
m=[q**(mp.mpf(k)*(k-1)/2) for k in range(2*N+1)]
def cheb(m,N):
    a=[m[1]/m[0]];b=[m[0]]; sm=[mp.mpf(0)]*(2*N); s=m[:2*N]
    for k in range(1,N):
        t=[mp.mpf(0)]*(2*N)
        for l in range(k,2*N-k): t[l]=s[l+1]-a[k-1]*s[l]-b[k-1]*sm[l]
        a.append(t[k+1]/t[k]-s[k]/s[k-1]); b.append(t[k]/s[k-1]); sm,s=s,t
    return a,b
a,b=cheb(m,N)
n=np.arange(N)
print('recurrence vs closed form', max(abs(a[k]/(q**(2*k-1)*(q+1)-q**(k-1))-1) for k in range(N))<mp.mpf(10)**-50, max(abs(b[k]/(q**(4*k-3)*(1-q**(-k)))-1) for k in range(1,N))<mp.mpf(10)**-50)
# closed form confirmed: use it for large N
def ab(N):
    return [q**(2*k-1)*(q+1)-q**(k-1) for k in range(N)],[mp.mpf(1)]+[q**(4*k-3)*(1-q**(-k)) for k in range(1,N)]
mp.mp.dps=60
def rho(x,N):
    A,B=ab(N); p0=mp.mpf(0);p1=mp.mpf(1);S=p1**2
    for k in range(N-1):
        p2=((x-A[k])*p1-(mp.sqrt(B[k]) if k else 0)*p0)/mp.sqrt(B[k+1]); p0,p1=p1,p2; S+=p1**2
    return 1/S
for N_ in (50,100,200,400,800): print('median digital band = max mass',N_,mp.nstr(rho(mp.e**(-s2/2),N_),8),'  max mass at strike 1',mp.nstr(rho(mp.mpf(1),N_),8))
