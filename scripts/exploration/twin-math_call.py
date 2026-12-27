"""(1) Largest and smallest call over the N-extremal laws (lognormal one-date moments): nodes = zeros of the Christoffel-Darboux kernel K(.,x0), masses rho. S_0=1, mean 1, log-variance v.
(2) Explicit twin (1+eps Z)P: E[Z f(S_T)] = Mellin integral of prod_n erf((n-z) sigma sqrt(l_n/2)); windows optimised; Monte Carlo check at v=1."""
import numpy as np, mpmath as mp, math
from scipy.special import erf
from scipy.optimize import minimize
mp.mp.dps=50
Ncdf=lambda x:.5*math.erfc(-x/math.sqrt(2)); npdf=lambda x:math.exp(-x*x/2)/math.sqrt(2*math.pi)
def bs(K,v): d=(math.log(1/K)+v/2)/math.sqrt(v); return Ncdf(d)-K*Ncdf(d-math.sqrt(v)),Ncdf(d-math.sqrt(v))
def extremes(v,K,N,ngrid=260,nn=30):
    q=mp.exp(mp.mpf(v)); al=[q**(2*n-1)*(q+1)-q**(n-1) for n in range(N)]; sb=[mp.mpf(0)]+[mp.sqrt(q**(4*n-3)*(1-q**(-n))) for n in range(1,N+1)]
    def P(x):
        p=[mp.mpf(1),(x-al[0])/sb[1]]
        for n in range(1,N-1): p.append(((x-al[n])*p[n]-sb[n]*p[n-1])/sb[n+1])
        return np.array([float(t) for t in p])
    sv=math.sqrt(v); g=np.linspace(-6.5*sv-v/2,6.5*sv+2.5*v,ngrid); A=np.array([P(mp.exp(mp.mpf(t))) for t in g])
    h=3*v; res=[]
    for j in range(nn):
        t0=math.log(K)+h*j/nn; p0=P(mp.exp(mp.mpf(t0))); f=A@p0; f=f/np.linalg.norm(A,axis=1)
        xs=[t0]
        for i in np.nonzero(f[:-1]*f[1:]<0)[0]:
            a,b,fa=g[i],g[i+1],f[i]
            for _ in range(7):
                # secant/bisection
                m=a-(a-b)*fa/(fa-fb) if (fb:=(P(mp.exp(mp.mpf(b)))@p0))*fa<0 and abs(fa)<1e3*abs(fb) and abs(fb)<1e3*abs(fa) else (a+b)/2
                fm=P(mp.exp(mp.mpf(m)))@p0
                if fm*fa<=0: b=m
                else: a,fa=m,fm
                if abs(b-a)<1e-9 or fm==0: break
            xs.append(m)
        w=np.array([1/np.sum(P(mp.exp(mp.mpf(x)))**2) for x in xs]); X=np.exp(xs)
        res.append((w.sum(),(w*X).sum(),(w*X*X).sum()/math.exp(v),(w*np.maximum(X-K,0)).sum()))
    r=np.array(res); C=bs(K,v)[0]; ok=(abs(r[:,0]-1)<1e-4)&(abs(r[:,1]-1)<2e-4)
    return r[ok,3].max()-C,r[ok,3].min()-C,C,ok.sum(),abs(r[ok,:3]-1).max()
for v,N in((.04,150),(.25,40),(1.,16)):
    u,d,C,o,e=extremes(v,1.0,N); k=math.sqrt(v)/2
    print('v=%.2f N=%d ATM call %.5f: up %.6f (%.2f%%), down %.6f (%.2f%%); small-v constants (3/8, 3/4) phi v^1.5: %.6f %.6f; usable nodes %d, moment check %.1e'%(v,N,C,u,100*u/C,d,100*d/C,.375*npdf(k)*v**1.5,-.75*npdf(k)*v**1.5,o,e),flush=True)
# (2) explicit twin
y=np.linspace(-40,40,1601)
def H(z,l): 
    n=np.arange(len(l))[:,None]; return np.prod(erf((n-z[None,:])*np.sqrt(l/2)[:,None]),0)
def effect(l,v,K,kind):
    c=.5; s=1/math.sqrt(v); yy=y*s*.35; z=c+1j*yy; m=np.exp(v*z*(z-1)/2)*H(z,l)
    ker=K**(1-z)/(z*(z-1)) if kind=='call' else K**(-z)/z
    return float(np.sum(m*ker).real*(yy[1]-yy[0])/(2*math.pi))
def lens(p,v,N=400,used=.97):
    a,n1,B=np.exp(p); n=np.arange(N); w=B*np.log(n+2)/(n+n1)**2; w[0]=a*w[1:].sum(); return used*v*w/w.sum()
for v in (4.,1.,.25,.04):
    for kind in('call','digital'):
        best=max((minimize(lambda p:-abs(effect(lens(p,v),v,1.,kind)),x0,method='Nelder-Mead',options=dict(maxiter=60)) for x0 in([0.,1.,0.],[-1.,2.5,0.])),key=lambda r:-r.fun)
        l=lens(best.x,v); ref=bs(1.,v)[0 if kind=='call' else 1]
        print('v=%.2f %-7s explicit twin: |E Z F|=%.3e = %.3g%% of the price %.4f; windows/v: %s; min n sqrt(l_n) tail %.2f'%(v,kind,-best.fun,-100*best.fun/ref,ref,np.round(l[:6]/v,3),399*math.sqrt(l[-1])),flush=True)
        if kind=='call' and v==1.: L=l
rng=np.random.default_rng(3); M=400000; Z=np.ones(M); X=np.zeros(M); nn=len(L)
for i in range(nn): g=rng.standard_normal(M)*math.sqrt(L[i]); X+=g; Z*=np.sign(i*L[i]-g)
S=np.exp(X+rng.standard_normal(M)*math.sqrt(1-L.sum())-.5); F=Z*np.maximum(S-1,0); IV=Z/S
print('MC v=1: E Z(S-1)+ = %.5f +- %.5f, formula %.5f ; E Z/S = %.5f +- %.5f, formula %.5f'%(F.mean(),F.std()/M**.5,effect(L,1.,1.,'call'),IV.mean(),IV.std()/M**.5,(math.e*H(np.array([-1+0j]),L)).real[0]))
