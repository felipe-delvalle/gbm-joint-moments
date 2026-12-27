"""Case 3: exact L2 error of P_delta against the stochastic exponential, moments, Monte Carlo of the formula,
and the disappearance of the one-date perturbation sin(pi W_1/sigma) when intermediate dates are added."""
import numpy as np
from mpmath import mp, mpf, exp, pi, sqrt, binomial, mpc, sin, re, conj
mp.prec=300
def err(fs,v):   # f_j complex, v=(gh)^2 delta; ||P-E(f)||^2/||E(f)||^2
    a=b=c=mpf(1); ev=exp(v)-1
    for f in fs:
        a*=1+abs(f)**2*ev; b*=1+f*(exp(conj(f)*v)-1); c*=exp(abs(f)**2*v)
    return (a+c-2*re(b))/c
print('real step f=(1.3,-0.7), gh=0.9, T=1: n, relative error^2, n*error^2')
for n in (2,8,32,128,512):
    fs=[mpf('1.3')]*(n//2)+[mpf('-0.7')]*(n//2); e=err(fs,mpf('0.81')/n); print(n,'%.4e %.3f'%(float(e),float(n*e)))
def mom(f,v,p):  # E(1+f(rho-1))^p, rho=exp(X-v/2), X~N(0,v): E rho^m=exp(m(m-1)v/2)
    s=mpf(0)
    for m in range(p+1):
        c=sum(binomial(m,k)*(-1)**(m-k)*exp(mpf(k*(k-1))*v/2) for k in range(m+1)); s+=binomial(p,m)*f**m*c
    return s
print('E P^(2l) for l=1,2,3 (bounded in n):')
for n in (8,64,512): print(n,[ '%.4f'%float((mom(mpf('1.3'),mpf('0.81')/n,2*l)*mom(mpf('-0.7'),mpf('0.81')/n,2*l))**(n//2)) for l in (1,2,3)])
print('limit exp(l(2l-1) int f^2 g^2h^2):',[ '%.4f'%float(exp(l*(2*l-1)*mpf('0.81')*(mpf('1.69')+mpf('0.49'))/2)) for l in (1,2,3)])
rng=np.random.default_rng(1); n=8; v=.81/n; X=rng.normal(0,np.sqrt(v),(2000000//8*2,n)); r=np.exp(X-v/2); f=np.array([1.3]*4+[-.7]*4)
P=np.prod(1+f*(r-1),1); E=np.exp((f*X).sum(1)-(f*f).sum()*v/2); d=(P-E)**2
print('MC n=8: E(P-E(f))^2 = %.5f +- %.5f, formula %.5f'%(d.mean(),d.std()/len(d)**.5, float(err(list(map(mpf,f)),mpf(v))*exp(mpf((f*f).sum()*v)))))
# (S,1/S), sigma=1: target exp(i pi W_1/sigma), dates j/n
print('distance^2 (relative, upper bound) of exp(i pi W_1) from polynomials in S,1/S on n dates (exactly 1 for n=1: orthogonal)')
for n in (1,4,16,64,256,1024,4096): print(n,'%.4e'%float(err([mpc(0,pi)]*n,mpf(1)/n)))
# exact normal-equation projection for n dates: products over blocks of 1-d distances give 1-(1-d1)^n form
print('F1: E[sin(<w,W>) prod S^z] by the Gaussian formula, sigma=.7, 3 dates, random integers (max abs / E M):')
s=0.7; t=np.array([.4,1.,1.7]); C=np.minimum.outer(t,t); w=np.pi/s*np.linalg.solve(C,np.eye(3)[0]); m=0
for z in rng.integers(-5,6,(2000,3)): m=max(m,abs(np.sin(s*z@C@w)*np.exp(-.5*w@C@w)))
print('%.1e'%m, ' var of <w,W>: %.2f'%(w@C@w),'; half-integer power at date 1 (seen by an earlier date):','%.3e'%(np.sin(np.pi/2)*np.exp(-.5*w@C@w)))
# F2: one simple return already separates the staircase twin. E_Q[R]/E[R]-1 = eps*E[Z R]/E R, R=S_{b0}/S_{b1}
from scipy.stats import norm
for sg in (1.,3.,5.):
    b=1/np.sqrt(np.arange(400002)+1); l=b[:-1]-b[1:]; k=np.arange(len(l)); a=k*sg*np.sqrt(l)
    print('F2 sigma=%g: relative change of the mean simple return over J_0 per unit eps: %.4e'%(sg,(1-2*norm.cdf(sg*np.sqrt(l[0])))*np.exp(np.log1p(-2*norm.cdf(-a[1:])).sum())))
