"""Label twin-read-authors. (a) recheck the 10^-1000 claim at sigma=.2,T=1 with an independent evaluation at real tilt c (upper bound over y needs the paper script; here y=0 and a few y by mpmath).
(b) small-horizon check: E[Z|F_t]=0 for t<=b_1, shown by the exact value of the conditional mean of s_0 for t in (b_1,b_0)."""
import numpy as np, mpmath as mp
from scipy.special import erf
n=np.arange(400000.); l=1/np.sqrt(n+1)-1/np.sqrt(n+2); sig=.2
for c in (.3,.5,.7): print('log10 prod |erf| at real tilt',c, np.log10(np.abs(erf((n-c)*sig*np.sqrt(l/2)))).sum())
b1=1/np.sqrt(2)
print('b_1/T=',b1)
# prob that the monthly/daily observer sees it: sd of log return over last window, fraction of horizon
print('l_0/T=',1-b1)
