# Looks for a counterexample to S_0 (alpha R'/R >= 1/2) among nasty radial potentials.   python -B stress.py SEED   (9 s)
import sys, time, numpy as np
rng=np.random.default_rng(int(sys.argv[1])); n=170; t0=time.time()
x,w=np.polynomial.legendre.leggauss(n)
L0=lambda x:np.where(x<1e-3,x*x/2-x**3/3+x**4/4,x-np.log1p(x))
T1=lambda x:x*x/(1+x)-1.5*L0(x); dT=lambda x:.5*x*x*(1-x)/(1+x)**2
als=np.geomspace(.03,6,14); best=[]
while time.time()-t0<9:
    R=8.; r=R*(x+1)/2; wr=w*R/2; kind=rng.integers(0,5); s=np.exp(rng.uniform(-2.2,0)); c=rng.uniform(.5,5); h=np.exp(rng.uniform(-3,2.3))
    env=np.exp(-(r/rng.uniform(2,6))**4)
    sg=lambda y:1/(1+np.exp(-np.clip(y,-60,60)))
    v={0:env*(1+h*np.exp(-((r-c)/s)**2)),1:env*(1-.999*np.exp(-((r-c)/s)**2))*3,2:env*(1+h*sg((r-c)/s)),3:env*(1+h*sg((c-r)/s)),4:env*(r*r+s*s)**rng.uniform(-.95,2)}[int(kind)]
    sq=np.sqrt(v*wr)*r; lr=np.log(np.minimum.outer(r,r)/np.maximum.outer(r,r)); rg=np.maximum.outer(r,r); lam=[];mu=[]
    for l in range(34):
        e=np.maximum(np.linalg.eigvalsh(sq[:,None]*sq[None,:]*np.exp(l*lr)/rg/(2*l+1)),0); lam.append(e); mu.append(np.full(n,2*l+1.))
    lam=np.concatenate(lam); mu=np.concatenate(mu); tail=np.sum(wr*v**2*r**3)/68
    for a in als: 
        Rr=np.sum(mu*T1(a*lam))+.25*a*a*tail; best.append((float((np.sum(mu*dT(a*lam))+.5*a*a*tail)/Rr),int(kind),round(float(a),3),round(float(c),2),round(float(s),3),round(float(h),2)))
best.sort(); print("seed",sys.argv[1],"samples",len(best)//14,"smallest exponents:",best[:4])
