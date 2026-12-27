"""High precision version of the explicit one-date functional of (S,S^sqrt2): zeros on Lambda, size, L2 lower bounds."""
import sys
from mpmath import mp, mpf, sqrt, pi, exp, cos, sin
mp.dps=45; s2=sqrt(mpf(2)); R=22
L=sorted(v for v in (i+j*s2 for i in range(R+1) for j in range(R+1)) if 0<v<=R); L4=[1/v**4 for v in L]
A=1/(2*s2); tail=A/mpf(R)**2
def Pi(z4):
    p=exp(-z4*tail)
    for q in L4: p*=1-z4*q
    return p
hy=mpf('0.02'); Y=[k*hy for k in range(1,601)]; PY=[y*Pi(y**4) for y in Y]
hw=mpf('0.2'); W=[k*hw for k in range(0,171)]
SN=[]
for w in W:                                    # sin(w y_k) by rotation
    c,s=cos(w*hy),sin(w*hy); a,b=c,s; r=[]
    for _ in Y: r.append(b); a,b=a*c-b*s,b*c+a*s
    SN.append(r)
def f_(B):
    g=[p*exp(-B*y*y) for p,y in zip(PY,Y)]
    return [mp.fdot(g,r)*hy/pi for r in SN]
def lap(f,x): return 2*hw*sum(v*mp.sinh(x*w) for v,w in zip(f,W))   # f odd
def g(z,B): return z*exp(B*z*z)*Pi(z**4)
print('zeros used up to',R,':',len(L),' 2(K+B)=2 pi A+2B; 2 pi A = %.3f'%(2*pi*A))
for B,t in (('1.25','5'),('1.35','6'),('1.6','8')):
    B,t=mpf(B),mpf(t); f=f_(B); F=[v*exp(w*w/2/t)*sqrt(2*pi*t) for v,w in zip(f,W)]; m=max(abs(v) for v in F); k=max(range(len(F)),key=lambda i:abs(F[i]))
    tl=lambda x:float(abs(lap(f,x))/m/exp(x*x*t/2))
    print('t=%s B=%s sup|F|=%.4g at w=%.1f, |F|/sup at w=26,30,34: %s'%(t,B,m,W[k],' '.join('%.1e'%float(abs(F[i])/m) for i in (130,150,170))))
    print('  on Lambda  :',' '.join('%.0e'%tl(x) for x in (mpf(1),s2,mpf(2),1+s2,2*s2,mpf(3))),' | off Lambda (.5,1.2,1.7):',' '.join('%.1e'%tl(mpf(x)) for x in ('.5','1.2','1.7')),' | g(.5)=%.8f integral=%.8f'%(g(mpf('.5'),B),lap(f,mpf('.5'))),flush=True)
for t in ('2.6','3','3.5','5'):
    t=mpf(t); best=(0,0)
    for q in (.3,.45,.6,.75,.9):
        lo=pi*A; hi=t-pi*A
        if hi<=lo: break
        B=lo+(hi-lo)*mpf(q); f=f_(B); N=2*hw*sum(v*v*exp(w*w/2/t) for v,w in zip(f,W))*sqrt(2*pi*t)
        best=max(best,(float(g(mpf('.5'),B)**2*exp(-t/2)/N),float(B)))
    print('t=%s: lower bound for squared distance of E(1/2) %.4f at B=%.2f'%(t,*best),flush=True)
