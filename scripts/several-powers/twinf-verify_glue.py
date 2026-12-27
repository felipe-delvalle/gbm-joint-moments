"""Gluing: T=3 is above the one-date threshold 2.2214. One date T: distance stalls. Dates 1.5 and 3: it keeps falling.
A monomial at dates (u,2u) has exponents (m1+m2, m2), m1,m2 in Lambda."""
import importlib.util,time
from mpmath import mp, mpf, sqrt
sp=importlib.util.spec_from_file_location('f','twinf-verify_fock.py'); f=importlib.util.module_from_spec(sp); sp.loader.exec_module(f)
mp.prec=2500; t0=time.process_time(); s2=sqrt(mpf(2)); h=mpf('0.5')
L=f.lam([mpf(1),s2],mpf(12))
o=f.dist([(v,) for v in L][:60],(h,),mpf(3)); print('one date T=3: N=15,30,60',' '.join('%.3e'%o[k-1] for k in (15,30,60)))
two=sorted([(a+b,b) for a in L for b in L if a+b<=mpf(9)],key=lambda v:v[0]**2+v[1]**2)[:150]
o=f.dist(two,(h,h),mpf(3)/2); print('dates 1.5,3 : N=15,30,60,100,150',' '.join('%.3e'%o[k-1] for k in (15,30,60,100,150)),'cpu %.0f'%(time.process_time()-t0),flush=True)
# control: S alone, same two dates (twins exist, so this must stall)
N0=[mpf(k) for k in range(12)]
c=sorted([(a+b,b) for a in N0 for b in N0],key=lambda v:v[0]**2+v[1]**2)[:70]
o=f.dist(c,(h,h),mpf(3)/2); print('S alone, dates 1.5,3: N=15,30,70',' '.join('%.3e'%o[k-1] for k in (15,30,70)))
# the shifted system of the gluing step: block-1 exponents m2+Lambda, u=1.5, m2=sqrt2+1
o=f.dist([(v+1+s2,) for v in L][:60],(h,),mpf('1.5')); print('shifted exponents (1+sqrt2)+Lambda, u=1.5: N=15,30,60',' '.join('%.3e'%o[k-1] for k in (15,30,60)),'cpu %.0f'%(time.process_time()-t0))
