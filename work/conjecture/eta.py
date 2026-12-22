# How large could beta be in alpha S' >= beta S, S=alpha R' ?   python -B eta.py sphere   or   python -B eta.py SEED   (40 s, pointwise in E)
import sys, numpy as np, mpmath as mp, time
if sys.argv[1]=='sphere':
    mp.mp.dps=30; P=lambda a:(mp.pi*mp.sqrt(a-mp.mpf(1)/4+0j)/(2*mp.sqrt(a))*mp.coth(mp.pi*mp.sqrt(a-mp.mpf(1)/4+0j))).real
    S=lambda a:a**2.5*mp.diff(P,a); v=[(float(a*mp.diff(S,a)/S(a)),float(a)) for a in [mp.mpf(2)**(k/4.) for k in range(-12,40)]]; print("sphere: min alpha S'/S = %.4f at alpha=%.3f; last %.4f"%(*min(v),v[-1][0]))
else:
    import nonpert as Q; rng=np.random.default_rng(int(sys.argv[1])); lo=9; t0=time.time()
    while time.time()-t0<40:
        w=rng.uniform(.15,1.2); r0=rng.uniform(0,2.5); kind=rng.integers(3); V=[lambda r:np.exp(-((r-r0)/w)**2),lambda r:1/(1+np.exp((r-r0-.5)/(.3*w))),lambda r:np.exp(-(r/w)**2)+.5*np.exp(-((r-r0-1)/(.6*w))**2)][kind]
        r,K,D=Q.setup([0,.25,.5,.75,1,1.25,1.5,1.75,2,2.5,3,3.5,4,5,6.5,8,10,13],8); h=1e-5; v=V(r); dv=(V(r+h)-V(np.abs(r-h)))/(2*h); al=np.exp(rng.uniform(0,np.log(100))); E=np.exp(rng.uniform(np.log(.3),np.log(20))); lm=int(min(45,16+3*np.sqrt(al)))
        g=lambda x,l:Q.quant(r,K,D,v,dv,al,E,x,l)[1]*x; e=.01; q=lambda l:(g(1+e,l)-g(1-e,l))/(2*e*g(1,l)); a=q(lm); b=q(int(.7*lm))
        if abs(a-b)<.01 and a<lo: lo=a; print("eta %.4f kind %d w %.2f r0 %.2f al %.1f E %.2f"%(a,kind,w,r0,al,E),flush=True)
