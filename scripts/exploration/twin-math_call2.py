"""Replaces part (1) of twin-math_call.py (its root finder failed its own moment check). Scaled double-precision recurrence, vectorised bisection.
(1) range of a call over N-extremal laws with the lognormal moments; (2) MC check of the erf-product formula at v=4; (3) best product twin by alternating maximisation."""
import numpy as np, math
from scipy.special import erf
npdf=lambda x:math.exp(-x*x/2)/math.sqrt(2*math.pi); Ncdf=lambda x:.5*math.erfc(-x/math.sqrt(2))
def bs(K,v): d=(math.log(1/K)+v/2)/math.sqrt(v); return Ncdf(d)-K*Ncdf(d-math.sqrt(v)),Ncdf(d-math.sqrt(v))
def polys(t,v,N):               # orthonormal p_n(e^t), n<N, for log-variance v, mean 1; shape (N,len t)
    x=np.exp(np.atleast_1d(t)); p=[np.ones_like(x)]; pm=np.zeros_like(x)
    for n in range(N-1):
        r=math.sqrt(-math.expm1(-v*(n+1))); A=(x*math.exp(-(2*n+.5)*v)-(math.exp(v)+1)*math.exp(-1.5*v)+math.exp(-(n+1.5)*v))/r
        B=math.exp(-2*v)*math.sqrt(-math.expm1(-v*n))/r if n else 0.
        p.append(A*p[-1]-B*pm); pm=p[-2]
    return np.array(p)
def extremes(v,K,N,nn=48):
    sv=math.sqrt(v); g=np.arange(-7*sv-v/2,7*sv+2.5*v,v/12 if v<.5 else .02); A=polys(g,v,N); A/=np.linalg.norm(A,axis=0); out=[]
    for j in range(nn):
        t0=math.log(K)+3.6*v*j/nn; p0=polys(t0,v,N)[:,0]; f=p0@A; i=np.nonzero(f[:-1]*f[1:]<0)[0]; a=g[i].copy(); b=g[i+1].copy(); s=np.sign(f[i])
        for _ in range(45):
            m=(a+b)/2; fm=np.sign(p0@polys(m,v,N)); a=np.where(fm==s,m,a); b=np.where(fm==s,b,m)
        xs=np.append((a+b)/2,t0); w=1/np.sum(polys(xs,v,N)**2,0); X=np.exp(xs); out.append((w.sum(),(w*X).sum(),(w*X*X).sum()/math.exp(v),(w*np.maximum(X-K,0)).sum()))
    r=np.array(out); C=bs(K,v)[0]; return r[:,3].max()-C,r[:,3].min()-C,C,abs(r[:,:3]-1).max()
print('rho check v=.04:',1/np.sum(polys(-.02,.04,600)**2),'(mp 0.234312)   v=1:',1/np.sum(polys(-.5,1.,60)**2),'(mp 0.904377)')
for v,N in((.01,1500),(.04,500),(.09,250),(.25,90),(1.,30)):
    k=math.sqrt(v)/2; u,d,C,e=extremes(v,1.,N)
    print('v=%.2f ATM call %.5f: up %.6f (%+.2f%%), down %.6f (%+.2f%%); moment check %.1e; ratios to (3/8),(3/4) phi v^1.5: %.3f %.3f'%(v,C,u,100*u/C,d,100*d/C,e,u/(.375*npdf(k)*v**1.5),-d/(.75*npdf(k)*v**1.5)),flush=True)
# (3) alternating maximisation of E[prod h_n(X_n) f(S_T)], |h_n|<=1, E[h_n(X_n) e^{n X_n}]=0  (sigma=1, T=v)
def best(v,kind,Nw,B,n1,a,sweeps=25,seed=0):
    G=8192; Lx=9*math.sqrt(v)+1.5*v; x=(np.arange(G)-G//2)*2*Lx/G; dx=x[1]-x[0]
    n=np.arange(Nw); w=np.log(n+2)/(n+n1)**2; w[0]=a*w[1:].sum(); l=.98*v*w/w.sum(); rem=v-l.sum()
    ph=lambda s:np.exp(-x*x/(2*s))/math.sqrt(2*math.pi*s)*dx; D=np.array([ph(s) for s in l]); h=np.sign(n[:,None]*l[:,None]-x[None,:]+1e-15)
    F=np.maximum(np.exp(x-v/2)-1,0) if kind=='call' else (x>v/2)*1.
    fo=lambda q:np.fft.rfft(np.fft.ifftshift(q)); c=lambda q,Fq:np.fft.irfft(np.conj(fo(q))*Fq,G)     # E q(X) f(y+X)
    cap=np.exp(-np.maximum(np.abs(x)-.8*Lx,0)**2*50) if kind=='call' else 1.
    F=F*cap; Ff=np.fft.rfft(F)*np.conj(fo(ph(rem))); val=0
    for sw in range(sweeps):
        suf=[Ff]
        for i in range(Nw-1,0,-1): suf.append(suf[-1]*np.conj(fo(h[i]*D[i])))
        pre=np.ones_like(Ff)
        for i in range(Nw):
            g=np.fft.irfft(suf[Nw-1-i]*pre,G); T=g*np.exp(-np.clip(i*x,-700,700)); o=np.argsort(T); W=np.exp(-(x-i*l[i])**2/(2*l[i])); cs=np.cumsum(W[o]); j=np.searchsorted(cs,cs[-1]/2)
            hn=np.where(T>T[o[j]],1.,-1.); q=(W*hn).sum()-W[o[j]]*hn[o[j]]; hn[o[j]]=np.clip(-q/W[o[j]],-1,1); h[i]=hn; val=(g*hn*D[i]).sum()
            pre=pre*np.conj(fo(h[i]*D[i]))
    chk=max(abs((h[i]*np.exp(-(x-i*l[i])**2/(2*l[i]))).sum()*dx/math.sqrt(2*math.pi*l[i])) for i in range(Nw)); return val,chk,l,1-math.erf(Nw*math.sqrt(l[-1]/2))
for v,Nw in((4.,16),(1.,26),(.25,50)):
    for kind in('call','digital'):
        R=max((best(v,kind,Nw,1,n1,a)+(n1,a) for n1 in(1.,4.) for a in(.1,.5)),key=lambda r:r[0]); ref=bs(1.,v)[0 if kind=='call' else 1]
        print('v=%.2f %-7s best product twin found: %.3e = %.3g%% of %.4f; constraint error %.1e; first omitted window flip prob %.1e'%(v,kind,R[0],100*R[0]/ref,ref,R[1],R[3]),flush=True)
# (2) MC check at v=4 with a bounded payoff: E Z(1-S)^+ = E Z(S-1)^+
v=4.; n=np.arange(400); w=np.log(n+2)/(n+1.)**2; w[0]=.3*w[1:].sum(); l=.97*v*w/w.sum(); y=np.linspace(-14,14,1601); z=.5+1j*y
Hz=np.prod(erf((n[:,None]-z)*np.sqrt(l/2)[:,None]),0); fml=float((np.exp(v*z*(z-1)/2)*Hz/(z*(z-1))).sum().real*(y[1]-y[0])/(2*math.pi))
rng=np.random.default_rng(3); M=400000; Z=np.ones(M); X=np.zeros(M)
for i in n: g=rng.standard_normal(M)*math.sqrt(l[i]); X+=g; Z*=np.sign(i*l[i]-g)
S=np.exp(X+rng.standard_normal(M)*math.sqrt(v-l.sum())-v/2); F=Z*np.maximum(1-S,0); print('MC v=4: E Z(1-S)+ = %.5f +- %.5f ; formula %.5f'%(F.mean(),F.std()/M**.5,fml))
