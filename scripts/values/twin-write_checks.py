"""Label twin-write. Checks: (a) z=2 tilt again, fresh seeds; (b) Theorem 3: with m dates the product of m factors kills total degree <= m-1 and not degree m;
(c) one-step moments used in the rigidity proof; (d) Theorem 2: U uniform under moment tilts with b_n=T0/sqrt(n)."""
import numpy as np, math
from math import erf,sqrt,exp
sig=4.;N=400;n=np.arange(N,dtype=float); l=1/np.sqrt(n+1)-1/np.sqrt(n+2); r=[]
for seed in range(8):
    rng=np.random.default_rng(100+seed); M=200000; Z=np.ones(M)
    for k in range(N): Z*=np.sign(k*sig*l[k]-rng.standard_normal(M)*sqrt(l[k])-2*sig*l[k])
    r.append(Z.mean()*sqrt(M))
print('(a) z-scores',np.round(r,2),'chi2(8)=%.1f'%np.square(r).sum())
# (b) exact: E[prod s_n * prod S_tau] is proportional to prod_n (2Phi(n sig sqrt(l)-sig*int_Jn kappa/sqrt(l))-1)
rng=np.random.default_rng(5); s=0.7
worst={}; least={}
for m in (1,2,3,4,5):
    b=np.sort(rng.uniform(0.1,1,m))[::-1]; b=np.append(b,0.0); L=b[:-1]-b[1:]
    def val(dates,pw):
        out=1.
        for j in range(m):
            I=sum(p*max(0,min(t,b[j])-b[j+1]) for t,p in zip(dates,pw)); out*=erf((j*L[j]-I)*s/sqrt(2*L[j]))
        return abs(out)
    w=0
    for _ in range(4000):
        d=rng.integers(0,m); ds=rng.uniform(0,1.2,int(d)) if d else np.array([]); w=max(w,val(ds,[1]*int(d)))
    taus=[b[j+1]+0.5*L[j] for j in range(m)]
    print('(b) m=%d: largest |factor| over 4000 moments of degree <= m-1: %.1e; degree m, one date inside each interval: %.3e'%(m,w,val(taus,[1]*m)))
mu,s=0.05,0.3
for d in (1e-1,1e-2,1e-3):
    mm=mu-s*s/2; E=lambda k:exp(k*mm*d+k*k*s*s*d/2)
    x1=E(2)-2*E(1)+1-s*s*d; x2=E(4)-4*E(3)+6*E(2)-4*E(1)+1-2*s*s*d*(E(2)-2*E(1)+1)+(s*s*d)**2
    print('(c) step',d,'E xi/d^2 %.4f  E xi^2/d^2 %.4f'%(x1/d**2,x2/d**2))
from scipy.stats import norm,kstest
sig=2.;N=3000;k=np.arange(1,N+1.);l=1/np.sqrt(k)-1/np.sqrt(k+1);ps=[]
for t in range(12):
    M=20000; nd=rng.integers(1,4); ds=[1.0]+list(rng.uniform(0,1,nd)); pw=[1]+list(rng.integers(0,3,nd))
    bb=1/np.sqrt(np.arange(1,N+2.)); shift=np.array([sum(p*max(0,min(tt,bb[j])-bb[j+1]) for tt,p in zip(ds,pw)) for j in range(N)])*sig
    U=np.zeros(M)
    for j in range(N): U+=norm.cdf(rng.standard_normal(M)+(shift[j]-(j+1)*sig*l[j])/sqrt(l[j]))
    ps.append(kstest(U%1,'uniform').pvalue)
print('(d) KS p-values of U under 12 random moment tilts',np.round(ps,3))
