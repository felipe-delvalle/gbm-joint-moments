"""Checks of the moment-blind uniform variable U and the k-date blind variable V.
(a) exact: every admissible pattern kappa has an interval J_n (n>=1) on which kappa==n, if one date is >= T0.
(b) under the measure tilted by a random monomial, U is uniform on [0,1); under P itself (monomial=1) it is not; with J_0 added it is.
(c) V=sum of midpoint-bridge uniforms is uniform and independent of W at any k dates."""
import numpy as np, math
from fractions import Fraction as Fr
from scipy import stats
from scipy.special import ndtr
rng=np.random.default_rng(7)
T0=1.0; sig=1.0; Nn=3000; C=4.5
n=np.arange(1,Nn+1); l=np.where(n>=60,C*np.log(np.maximum(n,2))/(sig**2*n**2.),0); left=0.95-l.sum(); assert left>0
l[:59]=left/59; b=T0-np.concatenate([[0],np.cumsum(l)])           # J_n=(b[n],b[n-1]], n>=1
print('sum of lengths',l.sum(),'< T0')
def pattern():
    m=rng.integers(1,7); K=[(float(rng.choice([rng.uniform(0,2),b[rng.integers(0,40)],1-rng.uniform(0,.05)])),int(rng.integers(1,6))) for _ in range(m)]
    K.append((float(rng.uniform(1,3)),int(rng.integers(1,3)))); return K
def mean_k(K):   # integral of kappa over J_n
    s=np.zeros(Nn)
    for t,k in K: s+=k*np.clip(np.minimum(t,b[:-1])-b[1:],0,None)
    return s
bad=0; first={}
for _ in range(20000):
    I=mean_k(pattern()); hit=np.nonzero(np.abs(I-n*l)<1e-13*np.maximum(1,n))[0]
    hit=[h for h in hit if abs(I[h]/l[h]-n[h])<1e-7]
    if not hit: bad+=1
    else: first[int(n[hit[0]])]=first.get(int(n[hit[0]]),0)+1
print('(a) patterns without exact match:',bad,'of 20000; first n:',dict(sorted(first.items())))
M=20000
def U_of(I,extra0=False):
    out=np.zeros(M)
    for a in range(0,Nn,500):
        G=rng.standard_normal((M,min(500,Nn-a))); 
        out+=ndtr(G+((I[a:a+500]-n[a:a+500]*l[a:a+500])*sig/np.sqrt(l[a:a+500]))).sum(1)
    if extra0: out+=rng.random(M)
    return out%1
ps=[]
for _ in range(12):
    K=pattern(); ps.append(stats.kstest(U_of(mean_k(K)),'uniform').pvalue)
print('(b) KS p-values for U under 12 random tilts:',np.round(ps,3))
print('    U under P (no tilt): KS statistic',round(stats.kstest(U_of(np.zeros(Nn)),'uniform').statistic,3),'  with J_0 added: p =',round(stats.kstest(U_of(np.zeros(Nn),True),'uniform').pvalue,3))
# (c) k=2: three intervals; conditional law of V given two dates placed adversarially
k=2; I=[(0.1,0.3),(0.3,0.6),(0.6,0.9)]
for dates in ([0.2,0.45],[0.2,0.75],[0.45,0.75],[0.2,0.201]):
    pts=sorted(set([0]+[x for a,c in I for x in (a,(a+c)/2,c)]+dates)); D=np.diff(pts); W=np.concatenate([np.zeros((200000,1)),np.cumsum(rng.standard_normal((200000,len(D)))*np.sqrt(D),1)],1); w=lambda t:W[:,pts.index(t)]
    V=sum(ndtr((w((a+c)/2)-(w(a)+w(c))/2)/math.sqrt((c-a)/4)) for a,c in I)%1
    r=[max(abs(np.mean(np.exp(2j*np.pi*j*V)*np.exp(1j*(u*w(dates[0])+s*w(dates[1])))))for u in(0,1,-2)for s in(0,1.5,-1))for j in(1,2)]
    print('(c) dates',dates,'max |E e^{2 pi i j V} f(W_t1,W_t2)| over 9 test f, j=1,2:',np.round(r,4),'(noise 0.0022)')
