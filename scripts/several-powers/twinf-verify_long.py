"""(S,S^sqrt2): explicit one-date twin for long dates; growth bound; lattice count; Carleman formula in zeta=z^2."""
import numpy as np, functools
print=functools.partial(print,flush=True)
a,b=1.0,np.sqrt(2); A=1/(2*a*b); Rm=400.
i,j=np.meshgrid(np.arange(int(Rm/a)+1),np.arange(int(Rm/b)+1)); L=np.sort((a*i+b*j).ravel()); L=L[(L>0)&(L<=Rm)]
s=np.linspace(1,Rm,4000); n=np.searchsorted(L,s,side='right')+1
print('count: min of n(s)-A s^2 = %.3f (must be >=0), max of n(s)-A(s+a+b)^2 = %.3f (must be <=0)'%((n-A*s**2).min(),(n-A*(s+a+b)**2).max()))
tail=A/Rm**2   # sum_{lam>Rm} lam^-4
Lf=L
def logPi(z):            # log|prod(1-z^4/lam^4)|, tail to first order
    z=np.atleast_1d(z); return np.array([np.log(np.abs(1-w**4/L**4)+1e-300).sum()-(w**4).real*tail for w in z])
def sgnPi(y): return np.array([(-1.)**np.searchsorted(L,v) for v in y])   # zeros on the axes are simple
r=60.; th=np.linspace(0.02,np.pi/2-.02,40); v=logPi(r*np.exp(1j*th))/r**2
print('growth at |z|=60: max |log|Pi|/r^2-(pi/(2ab))|sin 2th|| = %.3f'%np.abs(v-np.pi/(2*a*b)*np.sin(2*th)).max(), '(pi A = %.4f)'%(np.pi*A))
# from here on a shorter list of zeros is enough (|z|<=14, resp. |zeta|<=800)
Rm=120.; L=Lf[Lf<=Rm]; tail=A/Rm**2
# explicit twin: g(z)=z exp(Bz^2) Pi(z), f=inverse Fourier of g(i.)
def twin(B,y1=14.,ny=4001,wm=26.,nw=1301):
    y=np.linspace(0,y1,ny); g=y*np.exp(-B*y*y+logPi(y))*sgnPi(y); h=y[1]
    w=np.linspace(-wm,wm,nw); f=np.array([(g*np.sin(x*y)).sum()*h/np.pi for x in w]); return w,f
def Gz(z,B): return z*np.exp(B*z*z+logPi(z)[0])*(-1.)**np.searchsorted(L,z)
print('thresholds: 2 pi A = %.3f (polynomials dense in some L^q, q>2, below), 4 pi A = %.3f (bounded density above)'%(2*np.pi*A,4*np.pi*A))
for B,t in ((1.35,6.),(1.6,8.)):
    w,f=twin(B); h=w[1]-w[0]; ph=np.exp(-w*w/2/t)/np.sqrt(2*np.pi*t); F=f/ph; ok=np.abs(f)>1e-13*np.abs(f).max()
    c=np.abs(F[ok]).max(); wm=w[ok][np.abs(F[ok]).argmax()]
    print('t=%g B=%g: sup|f/phi| on |w|<=%.1f is %.3g at w=%.2f; ratio at the edge %.2e of sup'%(t,B,w[ok].max(),c,wm,np.abs(F[ok][-1])/c))
    print('   E[F e^{lam W}]/(sup|F| E e^{lam W}) on Lambda:',' '.join('%.0e'%(abs((f*np.exp(x*w)).sum()*h)/c/np.exp(x*x*t/2)) for x in (0,1,b,2,1+b,2*b,3)),' off Lambda (.5,1.2,1.7):',' '.join('%.1e'%(abs((f*np.exp(x*w)).sum()*h)/c/np.exp(x*x*t/2)) for x in (.5,1.2,1.7)))
    print('   closed form g at .5: %.6e, integral %.6e'%(Gz(.5,B),(f*np.exp(.5*w)).sum()*h))
# certified type lower bounds for the L2 distance of E(1/2): |g(.5)|^2 e^{-t/2}/||F||^2 (numerical, not interval arithmetic)
for t in (3.,3.5,5.):
    best=0
    for B in np.linspace(.9,2.4,9)*t/5+.2:
        w,f=twin(B,ny=2001,nw=651); h=w[1]-w[0]; nn=((f*f)*np.exp(w*w/2/t)*np.sqrt(2*np.pi*t))
        k=np.abs(f)>1e-12*np.abs(f).max(); N=nn[k].sum()*h
        if nn[k][-1]*1e3>nn[k].max(): continue
        best=max(best,Gz(.5,B)**2*np.exp(-t/2)/N)
    print('t=%g: lower bound for the squared distance of E(1/2): %.4f'%(t,best))
# Carleman: H(zeta)=prod(1-zeta^2/lam^4), right half plane, r0=.5
Lz=L**2
def logH(z): return np.array([np.log(np.abs(1-(q/Lz)**2)).sum()-(q*q).real*tail for q in np.atleast_1d(z)])
for R in (50.,200.,800.):
    k=Lz<R; S=(1/Lz[k]-Lz[k]/R**2).sum(); th=(np.arange(1500)+.5)/1500*np.pi-np.pi/2
    arc=(logH(R*np.exp(1j*th))*np.cos(th)).mean()*np.pi/(np.pi*R)
    y=np.exp(np.linspace(np.log(.5),np.log(R),1500)); q=(1/y**2-1/R**2)*2*logH(1j*y)*y; ax=((q[1:]+q[:-1])/2).sum()*(np.log(R/.5)/1499)/(2*np.pi)
    print('Carleman R=%g: zeros %.4f, arc %.4f, axis %.4f, difference %.4f (must settle)'%(R,S,arc,ax,S-arc-ax))
