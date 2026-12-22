import sys, numpy as np, time
arg=sys.argv[1]; sys.argv=['x','9']+(['noU'] if len(sys.argv)>2 else [])
import words as S
t0=time.time()
def solve(c,mu_end=1e-10):
    X0=S.fullm(S.piv@(S.b0+c*S.b1)); r=np.linalg.norm(S.Aq@(S.piv@(S.b0+c*S.b1))-S.b0-c*S.b1); F=S.F; k,m=len(F),S.n; Id=np.eye(m)
    y=np.zeros(k); ta=np.linalg.eigvalsh(X0)[0]-1; mu=1.
    while mu>mu_end:
        for _ in range(60):
            X=X0+np.tensordot(y,F,1)-ta*Id; W=np.linalg.inv(X); W=(W+W.T)/2; WF=np.einsum('ab,kbc->kac',W,F,optimize=True)
            g=np.concatenate([mu*np.einsum('kaa->k',WF),[1-mu*np.trace(W)]]); A=WF.reshape(k,-1); B=WF.transpose(0,2,1).reshape(k,-1); h=-mu*np.einsum('kab,ba->k',WF,W)
            HH=np.block([[mu*(A@B.T),h[:,None]],[h[None,:],np.array([[mu*np.sum(W*W)]])]]); st=np.linalg.lstsq(HH,g,rcond=1e-15)[0]; dec=g@st; a=1.
            while a>1e-10 and np.linalg.eigvalsh(X0+np.tensordot(y+a*st[:-1],F,1)-(ta+a*st[-1])*Id)[0]<=0: a*=.5
            y=y+a*st[:-1]; ta+=a*st[-1]
            if dec<1e-7*mu: break
        mu*=.25
    X=X0+np.tensordot(y,F,1); return ta,X,mu*4*np.linalg.inv(X-ta*Id),r,mu*4
if __name__=="__main__":
    names=[f"{k}:{m}" for k,(L,_) in enumerate(S.blocks) for m in L]
    for c in [float(x) for x in arg.split(',')]:
        ta,X,Z,r,mu=solve(c); e,Q=np.linalg.eigh(Z)
        print(f"c={c}: tau*={ta:.6e} (mu {mu:.0e}, res {r:.0e}) Z eigs {np.round(e[::-1][:6],4)} ({time.time()-t0:.1f}s)",flush=True)
        if abs(ta)<1e-5:
            for q in range(1,5):
                if e[-q]>1e-3: print("     exposed:",[(names[a],round(float(Q[a,-q]),3)) for a in np.argsort(-abs(Q[:,-q]))[:6] if abs(Q[a,-q])>.05])
