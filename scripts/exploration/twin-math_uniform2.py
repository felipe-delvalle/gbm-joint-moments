"""Follow-up to twin-math_uniform.py: the p-value 0.002 there. Fresh seed; 200 tilts, only intervals that matter, exact Fourier factor too.
Exact statement: E_tilt e^{2 pi i j U} = prod_n chi_j(delta_n), chi_j(0)=0, so one zero factor kills all. Here: pooled p-values must be uniform."""
import numpy as np
from scipy import stats
from scipy.special import ndtr
exec(open('twin-math_uniform.py').read().split("bad=0;")[0].split('rng=np.random.default_rng(7)')[0])
rng=np.random.default_rng(12345)
exec('T0=1.0'+open('twin-math_uniform.py').read().split('T0=1.0',1)[1].split("bad=0;")[0])
M=20000; R=600     # later intervals: exponent c_n deterministic shift is irrelevant to uniformity once one factor is exactly uniform
p=[]
for _ in range(150):
    I=mean_k(pattern())[:R]; G=rng.standard_normal((M,R)).astype(np.float32)
    p.append(stats.kstest(ndtr(G+((I-n[:R]*l[:R])*sig/np.sqrt(l[:R]))).sum(1)%1,'uniform').pvalue)
p=np.array(p); print('150 tilts: share below 0.05:',(p<.05).mean(),' min',p.min(),' KS of the p-values against uniform: p =',stats.kstest(p,'uniform').pvalue)
