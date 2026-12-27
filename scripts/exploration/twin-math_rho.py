"""rho(K)=1/sum p_n(K)^2 for the lognormal of mean 1 and log-variance v: exact range of the digital price over all laws with the same one-date moments.
Recurrence alpha_n=q^{2n-1}(q+1)-q^{n-1}, beta_n=q^{4n-3}(1-q^{-n}), q=e^v (checked against the Chebyshev algorithm on raw moments)."""
import mpmath as mp, math
def rho(v,K,N):
    mp.mp.dps=60; q=mp.exp(mp.mpf(v)); al=lambda n:q**(2*n-1)*(q+1)-q**(n-1); be=lambda n:q**(4*n-3)*(1-q**(-n))
    p0=mp.mpf(1); p1=(K-al(0))/mp.sqrt(be(1)); s=p0**2+p1**2; out={}
    for n in range(1,N):
        p0,p1=p1,((K-al(n))*p1-mp.sqrt(be(n))*p0)/mp.sqrt(be(n+1)); s+=p1**2
        if n+1 in (N//4,N//2,N): out[n+1]=float(1/s)
    return out
for v,N in((1,60),(.25,200),(.09,600),(.04,1200),(.01,4000),(.0025,12000)):
    for k in (0.,1.,-1.):
        K=mp.exp(mp.mpf(k)*mp.sqrt(v)-mp.mpf(v)/2); r=rho(v,K,N); a=2*math.exp(-k*k/2)/math.sqrt(2*math.pi)*math.sqrt(v)
        print('v=%g k=%+.0f'%(v,k),{n:round(x,6) for n,x in r.items()},' ratio to 2 phi(k) sqrt v: %.4f'%(list(r.values())[-1]/a),flush=True)
