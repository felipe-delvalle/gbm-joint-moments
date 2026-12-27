"""Prices under twins. x=log(S_T/S_0)+v/2 = sqrt(v) G (martingale normalisation), v=sigma^2 T, S_0=1.
(1) exact range of a digital and a call over ALL laws with the lognormal moments (one-date moment problem): Gauss quadratures with a prescribed node,
    N large = N-extremal measures. This bounds every twin.
(2) explicit twin (1+eps Z)P: E[Z f(S_T)] by the erf-product (Mellin) formula, best window lengths by a crude search; Monte Carlo check at v=1."""
import numpy as np, mpmath as mp, math
from scipy.special import erf
from scipy.optimize import minimize
mp.mp.dps=60
def jacobi(v,N):
    # orthonormal polynomials for exp(sqrt(v)G - v/2): monic recurrence computed from moments by the q-formula, checked against Hankel determinants
    q=mp.exp(v)
    # weight lognormal(0,v): alpha_n=q^{2n-1/2}... derive: Stieltjes-Wigert, scale s=exp(-v/2)
    s=mp.exp(-mp.mpf(v)/2)
    a=[s*(q**(mp.mpf(2*n)+mp.mpf(1)/2)*(1+1/q)-q**(mp.mpf(n)-mp.mpf(1)/2)) for n in range(N)]
    b=[mp.mpf(0)]+[s**2*q**(4*n-3+mp.mpf(1)-mp.mpf(1))*(q**n-1)*q**(-n)*q**(mp.mpf(3)) for n in range(1,N)]
    return a,b
def chebyshev(v,N):
    # robust: modified Chebyshev algorithm from raw moments m_k=exp(v(k^2-k)/2)
    m=[mp.exp(mp.mpf(v)*(k*k-k)/2) for k in range(2*N)]
    a=[m[1]/m[0]]; b=[m[0]]; s0=[mp.mpf(0)]*(2*N); s1=m[:]
    for k in range(1,N):
        s2=[mp.mpf(0)]*(2*N)
        for l in range(k,2*N-k): s2[l]=s1[l+1]-a[k-1]*s1[l]-b[k-1]*s0[l]
        a.append(s2[k+1]/s2[k]-s1[k]/s1[k-1]); b.append(s2[k]/s1[k-1]); s0,s1=s1,s2
    return a,b
def quad(a,b,node):
    # Gauss-Radau with prescribed node: weights and nodes in float after similarity scaling
    N=len(a); p0,p1=mp.mpf(1),node-a[0]
    for k in range(1,N-1): p0,p1=p1,(node-a[k])*p1-b[k]*p0
    # p1=P_{N-1}(node), p0=P_{N-2}(node)
    aa=a[:N-1]+[node-b[N-1]*p0/p1]
    A=mp.matrix(N,N)
    for i in range(N):
        A[i,i]=aa[i]
        if i: A[i,i-1]=A[i-1,i]=mp.sqrt(b[i])
    E,Q=mp.eigsy(A); return [E[i] for i in range(N)],[Q[0,i]**2 for i in range(N)]
Ncdf=lambda x:.5*math.erfc(-x/math.sqrt(2)); npdf=lambda x:math.exp(-x*x/2)/math.sqrt(2*math.pi)
def bs(K,v): d=(math.log(1/K)+v/2)/math.sqrt(v); return Ncdf(d)-K*Ncdf(d-math.sqrt(v)),Ncdf(d-math.sqrt(v))
def onedate(v,K,N):
    mp.mp.dps=int(40+N*N*v*0.9); a,b=chebyshev(mp.mpf(v),N)
    # rho(K)=1/sum p_n(K)^2
    P=[mp.mpf(1),(K-a[0])/mp.sqrt(b[1])]
    for k in range(1,N-1): P.append(((K-a[k])*P[k]-mp.sqrt(b[k])*P[k-1])/mp.sqrt(b[k+1]))
    rho=float(1/mp.fsum(x*x for x in P)); C,D=bs(K,v); mp.mp.dps=30+int(6*N*v)
    out=[]
    for j in range(24):
        node=mp.exp(mp.log(K)+mp.mpf(2*v)*j/24); x,w=quad(a,b,node)
        out.append(float(mp.fsum(w[i]*max(x[i]-K,0) for i in range(len(x))))-C)
    return rho,max(out),min(out),C,D
if __name__=='__main__':
    for v,N in ((1.0,14),(1.0,20),(.25,20),(.25,28),(.04,30),(.04,44)):
        r,u,d,C,D=onedate(v,mp.mpf(1),N); k=abs(-math.sqrt(v)/2)
        print('v=%.2f N=%d ATM: digital range rho=%.5f (2 phi sqrt v=%.5f) digital value %.4f | call %.5f, up %.6f, down %.6f, as %% of premium %+.2f %+.2f ; small-v guess up %.6f down %.6f'%(v,N,r,2*npdf(k)*math.sqrt(v),D,C,u,d,100*u/C,100*d/C,npdf(k)*v**1.5/6,-npdf(k)*v**1.5/3),flush=True)
