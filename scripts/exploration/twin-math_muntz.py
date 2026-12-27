"""Relative squared L2 distance of e^{cW_t} from span{e^{lam W_t}: lam in Lambda, lam<=R}, one date.
Lambda=N (price alone), N+sqrt2 N (price and its power sqrt 2), Z (price and its inverse). Gram matrix exp(lam mu t), exact algebra in high precision."""
import mpmath as mp, math
mp.mp.dps=400
def dist(L,c,t):
    m=len(L); A=mp.matrix(m+1,m+1); P=list(L)+[c]
    # normalised vectors e^{lam W - lam^2 t/2}/norm : inner product exp(-(lam-mu)^2 t/2)
    G=[[mp.exp(-(mp.mpf(a)-b)**2*t/2) for b in P] for a in P]
    # Cholesky; last pivot = squared distance (relative)
    Lc=[[mp.mpf(0)]*(m+1) for _ in range(m+1)]
    for i in range(m+1):
        for j in range(i+1):
            s=G[i][j]-mp.fsum(Lc[i][k]*Lc[j][k] for k in range(j))
            if i==j:
                assert s>0; Lc[i][i]=mp.sqrt(s); last=s
            else: Lc[i][j]=s/Lc[j][j]
    return last
s2=mp.sqrt(2)
for t in (mp.mpf('0.3'),mp.mpf(1)):
    for R in (3,5,7,9):
        N=[mp.mpf(k) for k in range(R+1)]
        S=sorted(i+j*s2 for i in range(R+1) for j in range(R+1) if i+j*s2<=R)
        print('t=%s R=%d  N: %s   N+sqrt2 N (%d elements): %s'%(mp.nstr(t,2),R,mp.nstr(dist(N,mp.mpf('0.5'),t),6),len(S),mp.nstr(dist(S,mp.mpf('0.5'),t),6)),flush=True)
