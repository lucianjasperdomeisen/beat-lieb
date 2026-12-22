# Smallest ratio rho = 4|Y G^(1/2)|^2/f pointwise in E on random radial potentials; S_0 pointwise would need rho>=1/2.   python -B pointwise.py SEED   (40 s)
import sys, numpy as np
import nonpert as Q
rng=np.random.default_rng(int(sys.argv[1])); lo=9
import time; t0=time.time()
while time.time()-t0<38:
    kind=rng.integers(4); w=rng.uniform(.15,1.2); r0=rng.uniform(0,2.5); p=rng.uniform(.5,3); g=rng.uniform(.2,1)
    if kind==0: V=lambda r:np.exp(-((r-r0)/w)**2)
    elif kind==1: V=lambda r:1/(1+np.exp((r-r0-.5)/(.3*w)))
    elif kind==2: V=lambda r:(1+(r/w)**2)**(-p)*np.exp(-(r/6)**4)
    else: V=lambda r:g*np.exp(-((r-r0)/w)**2)+np.exp(-((r-r0-1.5)/(.6*w))**2)
    br=[0,.25,.5,.75,1,1.25,1.5,1.75,2,2.5,3,3.5,4,5,6.5,8,10,13]; r,K,D=Q.setup(br,8); h=1e-5; v=V(r); dv=(V(r+h)-V(np.abs(r-h)))/(2*h); al=np.exp(rng.uniform(np.log(1),np.log(400))); E=np.exp(rng.uniform(np.log(.3),np.log(30)))
    lm=int(18+3*np.sqrt(al)); lm=min(lm,60); f,y=Q.quant(r,K,D,v,dv,al,E,1.,lm); f2,y2=Q.quant(r,K,D,v,dv,al,E,1.,int(.7*lm))
    if abs(4*y/f-4*y2/f2)<.01 and 4*y/f<lo: lo=4*y/f; print("rho %.4f kind %d w %.2f r0 %.2f al %.1f E %.2f lmax %d"%(lo,kind,w,r0,al,E,lm),flush=True)
