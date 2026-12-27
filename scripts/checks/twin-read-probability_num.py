# label twin-read-probability: independent check of the call effect and the moment bands
import mpmath as mp, random, math
mp.mp.dps=60
sig=0.2;T=1.0
# (1) effect of explicit sign twin on ATM call, contour Re z=1/2: E[Z e^{z X}] , X=log(S_T/s0)
# F(z)=e^{(z^2-z)sig^2T/2} prod_n erf((n-z) sig sqrt(l_n/2))
def logabsF(u,N=20000):
    tot=(-0.25-u*u)*sig**2*T/2/math.log(10)
    z=mp.mpc(0.5,u)
    for n in range(N):
        l=T*(1/math.sqrt(n+1)-1/math.sqrt(n+2))
        a=sig*math.sqrt(l/2)
        w=a*(n-z)
        v=abs(mp.erf(w))
        tot+=float(mp.log10(v))
        if n>200 and a*n>4.5 and a*abs(u)<0.5*a*n: break
    return tot,n
mp.mp.dps=20
for u in (0,1,5,20,50,100,300):
    print('u',u,'log10|F|,n',logabsF(u))
