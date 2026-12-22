# Certificate search:  S_c = alpha R' - (1/2-c) R  as a sum of squares of words in G=(T+V+E)^{-1}, D_j, V_I  (weight dE, alpha=1).
# words.py builds words, identities and Gram blocks; solve.py maximises the smallest Gram eigenvalue; exact_identity.py checks c=1/2 over Q.
# token: ('V',idx) or ('D',j); cyclic word = tuple of (token, power of G after it).
import numpy as np, itertools, sys, time
from collections import defaultdict
t0=time.time()
def sw(tok): return (tok[0],tuple(sorted(1-i for i in tok[1])))
def canon(w):
    n=len(w); nd=sum(1 for t,_ in w if t[0]=='D'); best=None; sg=set()
    for s in (0,1):
        u=[(sw(t),p) for t,p in w] if s else list(w)
        rev=[(u[-k][0],u[(-k-1)%n][1]) for k in range(1,n+1)]
        for v,sgn in ((u,1),(rev,(-1)**nd)):
            for r in range(n):
                c=tuple(v[r:]+v[:r])
                if best is None or c<best: best=c; sg={sgn}
                elif c==best: sg.add(sgn)
    return best,(0 if len(sg)==2 else sg.pop())
def add(d,w,c):
    k,s=canon(list(w))
    if s*c: d[k]+=s*c
V=lambda *i:('V',tuple(sorted(i))); D=lambda j:('D',(j,))
def rel(w):                       # commute every D one step to the right: D G^n = G^n D - sum G^k V G^{n+1-k};  D V_I = V_I D + V_{I j}
    out=[]; n=len(w)
    for k,(t,p) in enumerate(w):
        if t[0]!='D': continue
        w2=w[k:]+w[:k]; (t,p)=w2[0]; rest=w2[1:]; j=t[1][0]; d=defaultdict(float); add(d,w2,1)
        pre=rest[-1]; body=rest[:-1]
        if p>0:
            add(d,[(t,0)]+body+[(pre[0],pre[1]+p)],-1)
            for q in range(1,p+1): add(d,[(V(j),p+1-q)]+body+[(pre[0],pre[1]+q)],1)
        else:
            (t1,p1)=rest[0]
            if len(rest)==1: add(d,[(t1,rest[0][1]),(t,0)] if False else [(t,p1),(t1,0)],-1)
            else: add(d,[(t,p1)]+rest[1:-1]+[(rest[-1][0],rest[-1][1]),(t1,0)],-1)
            if t1[0]=='V':
                nt=V(*(t1[1]+(j,)))
                add(d,[(nt,p1)]+rest[1:],-1)
        out.append(d)
    return out
def adx(w,j):                     # trace of [x_j, W_j] = 0:  [x_j,G^n]=-2 sum G^k D_j G^{n+1-k}, [x_j,D_k]=-delta_jk (sum over j)
    d=defaultdict(float)
    for k,(t,p) in enumerate(w):
        for q in range(1,p+1): add(d,w[:k]+[(t,q),(D(j),p+1-q)]+w[k+1:],-2)
        if t[0]=='D':
            i=t[1][0]; prv=w[k-1] if k>0 else w[-1]
            r=[(x,q) for m,(x,q) in enumerate(w) if m!=k]; m=(k-1) if k>0 else len(r)-1
            r[m]=(r[m][0],r[m][1]+p)
            if i==j: add(d,r,-3)
            else: add(d,[(('V' if x[0]=='V' else 'D',tuple(sorted(i if y==j else y for y in x[1]))),q) for x,q in r],-1)
    return d
def comps(p,n):
    if n==1: yield (p,); return
    for a in range(p+1):
        for r in comps(p-a,n-1): yield (a,)+r
def gapok(w):
    n=len(w); vs=[k for k in range(n) if w[k][0][0]=='V']
    for a,k in enumerate(vs):
        s=0; m=k
        while True:
            s+=w[m][1]; m=(m+1)%n
            if m in vs: break
        if s<1 : return False
    return True
def words(tokens,p):
    seen=set()
    for perm in set(itertools.permutations(tokens[1:])):
        for c in comps(p,len(tokens)):
            w=list(zip((tokens[0],)+perm,c))
            if gapok(w):
                k,s=canon(w)
                if s and k not in seen: seen.add(k); yield list(k)
i,j=0,1; ids=[]
fam=[([V(i),V(i),D(j),D(j)],5),([V(i),V(j),D(i),D(j)],5),([V(i,j),V(i),D(j)],5),([V(i,i),V(j),D(j)],5),([V(i),V(i),V(j),D(j)],6)]
for tk,p in fam:
    for w in words(tk,p): ids+=rel(w)
xf=[([V(i),V(i),D(j)],4,j),([V(i),V(j),D(i)],4,j),([V(i,j),V(i)],4,j),([V(i,i),V(j)],4,j),([V(i),V(i),V(j)],5,j)]
def rawwords(tokens,p):
    for perm in set(itertools.permutations(tokens[1:])):
        for c in comps(p,len(tokens)):
            w=list(zip((tokens[0],)+perm,c))
            if gapok(w): yield w
for tk,p,jj in xf:
    for w in rawwords(tk,p): ids.append(adx(w,jj))
# target  S_c = -(3/2-c)/2 w1 - 2 w2 + w3 - 2 w4
S0=defaultdict(float); w1=defaultdict(float); add(w1,[(V(i),2),(V(i),2)],.5)
add(S0,[(V(i),2),(V(i),2)],-.75); add(S0,[(V(i),2),(V(i),1),(D(j),1),(D(j),1)],-2)
add(S0,[(V(i),2),(V(i),2),(V(j,j),2)],1); add(S0,[(V(i),2),(V(i),2),(V(j),1),(V(j),2)],-2)
# monomials X = G^a tok G^b tok ... G^c  -> (a,[tokens],[inner powers],c); class: a integer, c half-integer
ac=[(1,1.5),(2,.5)]
def B(x,y): return [(a,[x,y],[b],3.5-a-b) for a in (1,2) for b in (1,2,3) if 3.5-a-b>0]
def Dt(x,y): return [(0,[D(y),x],[a],c) for a,c in ac]          # D_y G^a V_x G^c
full=[(a,[V(i,j)],[],c) for a,c in ac]+B(V(i),V(j))+B(V(j),V(i))+Dt(V(i),j)+Dt(V(j),i)
tr=[(a,[V(i,i)],[],c) for a,c in ac]+B(V(i),V(i))+Dt(V(i),i)
one=[(1,[V(i)],[],1)]; oneh=[(a,[V(i)],[],2-a) for a in (.5,1.5)]
def prod(m,n,shift):
    a,ins,ps,c=m; a2,ins2,ps2,c2=n; f=sw if shift else (lambda t:t); s=(-1)**sum(t[0]=='D' for t in ins2)
    L=list(ins)+[f(t) for t in reversed(ins2)]; P=list(ps)+[c+c2]+list(reversed(ps2))+[a+a2]
    return [(x,int(round(p))) for x,p in zip(L,P)],s
blocks=[(full,'F'),(tr,'T'),(one,'F'),(oneh,'F')]; cols=[];pos=[]
for k,(S,ty) in enumerate(blocks):
    for p in range(len(S)):
        for q in range(p,len(S)):
            d=defaultdict(float); w,s=prod(S[p],S[q],ty=='T'); add(d,w,s*(1 if p==q else 2)); cols.append(d); pos.append((k,p,q))
if len(sys.argv)<3 or 'noU' not in sys.argv[2]:                 # U=V+E>=0 block: tr[Y U Y'^T], Y=G^a V_i G^b, b integer; U=G^{-1}+sum D_j D_j
    Y=[(.5,2),(1.5,1)]; k=len(blocks); blocks.append((Y,'U'))
    for p in range(2):
        for q in range(p,2):
            d=defaultdict(float); m=1 if p==q else 2; (a,b),(a2,b2)=Y[p],Y[q]; aa=int(a+a2)
            add(d,[(V(i),b+b2-1),(V(i),aa)],m); add(d,[(V(i),b),(D(j),0),(D(j),b2),(V(i),aa)],m); cols.append(d); pos.append((k,p,q))
rows={}; idx=lambda w: rows.setdefault(w,len(rows))
for d in cols+ids+[S0,w1]:
    for w in d: idx(w)
def mat(L):
    M=np.zeros((len(rows),len(L)))
    for k,d in enumerate(L):
        for w,c in d.items(): M[idx(w),k]+=c
    return M
Mg,Mi=mat(cols),mat(ids); keep=np.abs(Mi).sum(0)>0; Mi=Mi[:,keep]
Mi=np.unique(np.round(Mi,9),axis=1); U,s,_=np.linalg.svd(Mi,full_matrices=True); N=U[:,np.sum(s>1e-9*s[0]):]
Aq=N.T@Mg; b0=N.T@mat([S0])[:,0]; b1=N.T@mat([w1])[:,0]
print("words",len(rows),"identities",Mi.shape[1],"quotient dim",N.shape[1],"blocks",[len(b[0]) for b in blocks],"setup %.1fs"%(time.time()-t0))
_,s,Vt=np.linalg.svd(Aq); Nu=Vt[np.sum(s>1e-9*s[0]):].T; piv=np.linalg.pinv(Aq,rcond=1e-10)
off=np.cumsum([0]+[len(b[0]) for b in blocks]); n=off[-1]
def fullm(v):
    X=np.zeros((n,n))
    for (k,p,q),c in zip(pos,v): X[off[k]+p,off[k]+q]=c; X[off[k]+q,off[k]+p]=c
    return X
F=np.array([fullm(Nu[:,k]) for k in range(Nu.shape[1])]); Id=np.eye(n)
def tau(c,iters=40):
    b=b0+c*b1; x0=piv@b; r=np.linalg.norm(Aq@x0-b)
    if r>1e-8: return None,r
    X0=fullm(x0); y=np.zeros(len(F)); ta=np.linalg.eigvalsh(X0)[0]-1; mu=1.
    while mu>2e-6:
        for _ in range(iters):
            X=X0+np.tensordot(y,F,1)-ta*Id; W=np.linalg.inv(X); WF=np.einsum('ab,kbc->kac',W,F,optimize=True)
            g=np.concatenate([mu*np.einsum('kaa->k',WF),[1-mu*np.trace(W)]]); A=WF.reshape(len(F),-1); Bm=WF.transpose(0,2,1).reshape(len(F),-1)
            h=-mu*np.einsum('kab,ba->k',WF,W); HH=np.block([[mu*(A@Bm.T),h[:,None]],[h[None,:],np.array([[mu*np.sum(W*W)]])]])
            st=np.linalg.solve(HH+1e-13*np.trace(HH)*np.eye(len(HH)),g); dec=g@st; a=1.
            while a>1e-9 and np.linalg.eigvalsh(X0+np.tensordot(y+a*st[:-1],F,1)-(ta+a*st[-1])*Id)[0]<=0: a*=.5
            y=y+a*st[:-1]; ta+=a*st[-1]
            if dec<1e-5*mu: break
        mu*=.2
    return ta,X0+np.tensordot(y,F,1)
if __name__=="__main__":
    for c in [float(x) for x in sys.argv[1].split(',')]:
        ta,_=tau(c); print("c=%g  tau*=%s   (%.1fs)"%(c,ta,time.time()-t0),flush=True)
