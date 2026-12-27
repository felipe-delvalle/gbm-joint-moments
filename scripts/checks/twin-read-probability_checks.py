# label: twin-read-probability. Exact check: order three is not enough (jump martingale), plus formula checks.
import sympy as sp
from itertools import combinations_with_replacement as cwr
s2,a,d1,d2,d3,d4=sp.symbols('s2 a d1 d2 d3 d4',positive=True)
lam=s2/a**2
def jump(k):  # log E[N_{t+d}^k/N_t^k]/d for N=prod(1+-a) at Poisson rate lam
    return sp.expand(lam*(sp.Rational(1,2)*((1+a)**k+(1-a)**k)-1))
def gbm(k): return sp.Rational(k*(k-1),2)*s2
for k in range(5): print(k, sp.simplify(jump(k)-gbm(k)))
# joint moments over 4 dates: exponent = sum_j d_j * rate(k_j+...+k_4)
D=[d1,d2,d3,d4]
for deg in (1,2,3,4):
    bad=0;tot=0
    for c in cwr(range(4),deg):
        k=[c.count(i) for i in range(4)]
        e=sum(D[j]*(jump(sum(k[j:]))-gbm(sum(k[j:]))) for j in range(4))
        tot+=1; bad+= sp.simplify(e)!=0
    print('degree',deg,'monomials',tot,'mismatches',bad)
