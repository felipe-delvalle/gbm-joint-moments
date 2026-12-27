"""True lower bounds: product twin with ALL windows. First Nw windows carry optimised |h_n|<=1 with E h_n e^{nX_n}=0; windows Nw<=n<5000 carry the sign s_n,
included exactly through E[s_n e^{iuX_n}] = e^{-u^2 l/2} erf((n-iu) sqrt(l/2)) (sigma=1, T=v). Replaces the truncated numbers of twin-math_call2.py part (3)."""
import numpy as np, math
from scipy.special import wofz, erf
Ncdf=lambda x:.5*math.erfc(-x/math.sqrt(2))
def run(v,kind,Nw,n1,a,ft,sweeps=14):
    G=4096; Lx=8*math.sqrt(v)+1.2*v; x=(np.arange(G)-G//2)*2*Lx/G; dx=x[1]-x[0]; u=2*np.pi*np.arange(G//2+1)/(G*dx)
    n=np.arange(Nw); w=np.log(n+2)/(n+n1)**2; w[0]=a*w[1:].sum(); l=(.99-ft)*v*w/w.sum(); N=np.arange(Nw,5000); wt=np.log(N)/N**2.; lt=ft*v*wt/wt.sum(); rem=.01*v
    mult=np.ones(len(u),complex)
    for i,s in zip(N,lt):
        A=i*math.sqrt(s/2)
        if A>5.5 and u[-1]**2*s<1e-6: continue
        b=u*math.sqrt(s/2); mult*=np.exp(-b*b)-np.exp(-A*A+2j*A*b)*wofz(b+1j*A)
    ph=lambda s:np.exp(-x*x/(2*s))/math.sqrt(2*math.pi*s)*dx; D=np.array([ph(s) for s in l]); h=np.sign(n[:,None]*l[:,None]-x[None,:]+1e-15)
    F=(np.maximum(1-np.exp(x-v/2),0) if kind=='call' else (x>v/2)*1.)*np.exp(-np.maximum(np.abs(x)-.85*Lx,0)**2*50)   # put has the same change as the call
    fo=lambda q:np.fft.rfft(np.fft.ifftshift(q)); Ff=np.fft.rfft(F)*np.conj(fo(ph(rem)))*mult
    for sw in range(sweeps):
        suf=[Ff]
        for i in range(Nw-1,0,-1): suf.append(suf[-1]*np.conj(fo(h[i]*D[i])))
        pre=np.ones_like(Ff)
        for i in range(Nw):
            g=np.fft.irfft(suf[Nw-1-i]*pre,G); T=g*np.exp(-np.clip(i*x,-600,600)); W=np.exp(-(x-i*l[i])**2/(2*l[i])); o=np.argsort(T); cs=np.cumsum(W[o]); j=np.searchsorted(cs,cs[-1]/2)
            hn=np.where(T>T[o[j]],1.,-1.); q=(W*hn).sum()-W[o[j]]*hn[o[j]]; hn[o[j]]=np.clip(-q/W[o[j]],-1,1); h[i]=hn; val=(g*hn*D[i]).sum(); pre=pre*np.conj(fo(h[i]*D[i]))
    return val,float(np.prod(erf(N*np.sqrt(lt/2)))),(Nw,n1,a,ft)
for v in(4.,1.):
    s=math.sqrt(v); ref=dict(call=2*Ncdf(s/2)-1,digital=Ncdf(-s/2))
    for kind in('call','digital'):
        R=[run(v,kind,Nw,n1,a,ft) for Nw in((12,) if v==4. else (20,)) for n1 in((1.,4.) if v==4. else (3.,)) for a in(.1,.4) for ft in(.15,.3)]
        b=max(R,key=lambda r:r[0]); print('v=%g %-7s lower bound %.3e = %.3g%% of %.4f ; tail factor %.3f ; (Nw,n1,a,tail share)=%s'%(v,kind,b[0],100*b[0]/ref[kind],ref[kind],b[1],b[2]),flush=True)
