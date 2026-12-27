"""Distances in L2 between E(z)=exp(zW-z^2 t/2) and span{E(lam): lam in Lambda}, exact Gram, high precision.
<E(a),E(b)> = exp(a b t) on one date; on blocks of length u: exp(u*sum a_k b_k)."""
import time
from mpmath import mp, mpf, exp, sqrt, pi, log
def lam(gens, R, zero=True):
    s={(0,)*len(gens):mpf(0)}; front=list(s.items())
    while front:
        new=[]
        for k,v in front:
            for i,g in enumerate(gens):
                kk=k[:i]+(k[i]+1,)+k[i+1:]
                if kk not in s and v+g<=R: s[kk]=v+g; new.append((kk,v+g))
        front=new
    out=sorted(s.values()); d=[]
    for v in out:
        if not d or v-d[-1]>mpf(10)**-20: d.append(v)
    return d
def dist(vecs, target, u):
    """vecs: list of exponent tuples (one per block); returns list of normalised d^2 after each vector"""
    n=len(vecs); L=[]; y=[]; tn=exp(u*sum(z*z for z in target)); rem=tn; out=[]
    for i in range(n):
        a=vecs[i]; row=[]
        for j in range(i):
            b=vecs[j]; s=exp(u*sum(p*q for p,q in zip(a,b)))
            Lj=L[j]
            s-=mp.fdot(zip(row,Lj[:j])); row.append(s/Lj[j])
        d=exp(u*sum(p*p for p in a))-mp.fdot(zip(row,row))
        assert d>0,('precision',i)
        row.append(sqrt(d)); L.append(row)
        k=exp(u*sum(p*q for p,q in zip(a,target)))-mp.fdot(zip(row[:i],y))
        y.append(k/row[i]); rem-=y[-1]**2; out.append(float(rem/tn))
    return out
if __name__=='__main__':
    t0=time.process_time()
    mp.prec=5000
    s2=sqrt(mpf(2)); thr=float(pi/s2); print('threshold pi/(a1a2) for q=2: %.4f; Jensen 1/(2a1a2): %.4f'%(thr,float(1/(2*s2))))
    L=[(v,) for v in lam([mpf(1),s2],mpf(17))][:100]
    print('N=100 largest exponent',float(L[-1][0]))
    z=(mpf('0.5'),)
    for t in ('0.3','1','1.8','2.6','3.5','5'):
        o=dist(L,z,mpf(t)); print('Lambda=<1,sqrt2> t=%s  d2 at N=12,25,50,100:'%t,' '.join('%.3e'%o[k-1] for k in (12,25,50,100)), '%.0fs'%(time.process_time()-t0),flush=True)
    N0=[(mpf(k),) for k in range(40)]
    for t in ('0.3','1','2.6'):
        o=dist(N0,z,mpf(t)); print('Lambda=N0        t=%s  d2 at N=10,20,40:'%t,' '.join('%.3e'%o[k-1] for k in (10,20,40)))
    L3=[(v,) for v in lam([mpf(1),s2,sqrt(mpf(3))],mpf(12))][:100]
    for t in ('2.6','5'):
        o=dist(L3,z,mpf(t)); print('Lambda=<1,sqrt2,sqrt3> t=%s d2 at N=25,50,100:'%t,' '.join('%.3e'%o[k-1] for k in (25,50,100)),'%.0fs'%(time.process_time()-t0),flush=True)
