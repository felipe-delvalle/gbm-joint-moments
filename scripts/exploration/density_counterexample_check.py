# X lognormal(0,1); given X, Y uniform on (0, 1/(1+X^2)). Joint density (1+x^2) f(x) on 0<y<1/(1+x^2).
# Heyde's perturbation h=sin(2 pi ln x) hides from all moments of X; joint moments with Y must expose it.
from mpmath import mp, quad, exp, sin, pi, inf, sqrt, log
mp.dps=30
phi=lambda u: exp(-u*u/2)/sqrt(2*pi)
R=[-14,-6,-3,-1,0,1,3,6,9,14]
E=lambda g: quad(lambda u: g(u)*phi(u),R)
print('mass', E(lambda u:1))
for i in range(4): print('E[h X^%d]'%i, mp.nstr(E(lambda u: sin(2*pi*u)*exp(i*u)),5))
for i,j in [(0,1),(1,1),(2,1),(0,2),(3,2)]:
    print('E[h X^%d Y^%d]'%(i,j), mp.nstr(E(lambda u: sin(2*pi*u)*exp(i*u)/(1+exp(2*u))**j)/(j+1),8))
