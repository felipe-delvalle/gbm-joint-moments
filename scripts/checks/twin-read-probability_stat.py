# label twin-read-probability
# (A) stationary-return twin: block (0,T], window I*=(0,b] with target 0, staircase J_n in (b,T] accumulating at b.
# claim: every weight that is 0 on (0,h] and then non-increasing integer has a matching window. Randomised exact (Fraction) check.
import random
from fractions import Fraction as Fr
random.seed(5)
T=Fr(1);b=Fr(1,2)
def bn(n): return b+(T-b)*Fr(1,n+1)
def kap(h,dates,r): return 0 if r<=h else sum(r<=t for t in dates)
bad=0;N=20000
for _ in range(N):
    K=random.randint(0,7); h=Fr(random.randint(0,1000),1000); dates=[Fr(random.randint(0,1200),1000) for _ in range(K)]
    def const(lo,hi,v):
        pts=sorted({p for p in [h,*dates] if lo<p<hi}|{hi})
        return all(kap(h,dates,p)==v for p in pts) and kap(h,dates,(lo+pts[0])/2)==v
    ok=const(Fr(0),b,0) or any(const(bn(n+1),bn(n),n) for n in range(K+1))
    bad+=not ok
print('weights tested',N,'without a matching window',bad)
# control: the paper's own block (staircase accumulating at 0, no target-0 window) fails for such weights
bad=0
for _ in range(N):
    K=random.randint(1,7); h=Fr(random.randint(1,1000),1000); dates=[Fr(random.randint(0,1200),1000) for _ in range(K)]
    def const(lo,hi,v):
        pts=sorted({p for p in [h,*dates] if lo<p<hi}|{hi}); return all(kap(h,dates,p)==v for p in pts) and kap(h,dates,(lo+pts[0])/2)==v
    bad+=not any(const(Fr(1,n+2),Fr(1,n+1),n) for n in range(K+1))
print('control, paper block, no match',bad)
# (B) order three, continuous martingale: d<N>=s2(N^2+d Z N1^2)dt after t=1. conditional moments given F_1 (x=N1, z=Z), dates 1<=s<=t
import sympy as sp
u,v,s2,x,z,d=sp.symbols('u v s2 x z d',positive=True); a,c=sp.symbols('a c')
m2=sp.exp(s2*u)*x**2+d*z*x**2*(sp.exp(s2*u)-1)
print('m2 ode',sp.simplify(sp.diff(m2,u)-s2*(m2+d*z*x**2)), 'z-part/x^2:',sp.factor(m2.coeff(d*z) if False else sp.diff(m2,z)/x**2))
f=sp.Function('f'); sol=sp.dsolve(sp.Eq(f(u).diff(u),3*s2*(f(u)+d*z*x**3)),f(u),ics={f(0):x**3}).rhs
print('E[N^3|F1]=',sp.simplify(sol),' linear in z times x^3:',sp.simplify(sp.diff(sol,z,2))==0)
sol4=sp.dsolve(sp.Eq(f(u).diff(u),6*s2*(f(u)+d*z*x**2*m2)),f(u),ics={f(0):x**4}).rhs
print('z^2 part of E[N^4|F1] =',sp.simplify(sp.diff(sol4,z,2)/2))
