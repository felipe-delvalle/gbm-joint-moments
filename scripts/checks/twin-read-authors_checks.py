"""Label twin-read-authors.
(1) First twin: how much of Q_eps differs from P? Conditional mean of Z given F_t for t<=b_1 is a multiple of E[s_0]=0.
    Exact numbers: E[s_n | nothing], and one-date moment-free quantities E[Z g(S_t)].
(2) Germ twin: groups k of windows (with gaps), bits z_k that depend on LATER path data. Check under the tilt by M that
    E^M[prod_{k in A} z_k Z_k]=0 for degree <= K and not for a degree K+1 monomial that avoids the staircase."""
import numpy as np, itertools
rng=np.random.default_rng(11)
sig=1.7
# ---- (2) three groups, windows n=0..3 (K=3). Order backwards from T: group 0 first complete, then group 1, 2 interleaved, all before their coded data
# time blocks, latest first. Block 0: data D0 (one increment). group0 windows n=0..3 lie before D0; z_0 = bit of D0.
# group 1 windows and group 2 windows interleave, before group 0; z_1 = bit of group-0 window magnitudes, z_2 = another bit of D0 and group 0
order=[('D',0)]+[(0,n) for n in range(4)]+[(1,0),(2,0),(1,1),(2,1),(2,2),(1,2),(1,3),(2,3)]
L=np.array([.30,.25,.12,.10,.09,.05,.06,.08,.07,.06,.05,.06,.07])
b=np.concatenate([[L.sum()],L.sum()-np.cumsum(L)]); b[-1]=0
ix={w:i for i,w in enumerate(order)}
def run(dates,pw,M=2_000_000):
    kap=np.array([sum(p*max(0,min(t,b[i])-b[i+1]) for t,p in zip(dates,pw)) for i in range(len(L))])
    X=rng.standard_normal((M,len(L)))*np.sqrt(L)+sig*kap      # law tilted by the monomial
    s={}
    for (k,n),i in ix.items():
        if k!='D': s[(k,n)]=np.sign(n*sig*L[i]-X[:,i])
    Z=[np.prod([s[(k,n)] for n in range(4)],axis=0) for k in range(3)]
    f=lambda x:np.sign(np.sin(3*x+1.0))
    z0=f(X[:,ix[('D',0)]])
    mag=np.abs(X[:,ix[(0,0)]])                                   # orientation of the top window is not used
    z1=np.sign(np.cos(5*mag+2*X[:,ix[(0,2)]]))
    z2=np.sign(np.sin(4*mag+3*X[:,ix[('D',0)]]+X[:,ix[(0,1)]]))
    zz=[z0*Z[0],z1*Z[1],z2*Z[2]]
    out={}
    for r in (1,2,3):
        for A in itertools.combinations(range(3),r):
            v=np.ones(M)
            for k in A: v=v*zz[k]
            out[A]=v.mean()*np.sqrt(M)
    return out
T=b[0]
worst=0
allz=[]
for tr in range(12):
    d=rng.integers(0,4); ds=rng.uniform(0,T,int(d)); o=run(ds,[1]*int(d),400_000)
    allz+=list(o.values())
allz=np.array(allz); print('(2) degree<=3: %d z-scores, max |z| %.2f, mean square %.2f'%(len(allz),abs(allz).max(),(allz**2).mean()))
# degree 4: one date strictly inside each window of group 0
ds=[b[ix[(0,n)]+1]+0.5*L[ix[(0,n)]] for n in range(4)]
print('    degree 4, dates inside the windows of group 0:',{k:round(v,1) for k,v in run(ds,[1]*4,2_000_000).items()})
