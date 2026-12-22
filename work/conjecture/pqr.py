"""Exact check (words in G and d_i, dimension d=3) of the reformulation in notes.md:
   Y=C_j d_j, J=[d_j,C_j], A=(Y-Y*)/2=(C_j d_j+d_j C_j)/2, p=-tr A^2 G, q=tr J^2 G, r=tr J G A
   f=tr C_i C_i = 8p+4r   and   n=|Y G^(1/2)|^2 = p+q/4+r."""
import sympy as sp
R=sp.Rational
def tr(op):                                   # cyclic word with m G's -> multigraph on m cyclic slots
    out={}
    for w,c in op:
        k=w.index("G"); slot,pos=-1,{}
        for x in w[k:]+w[:k]:
            if x=="G": slot+=1
            else: pos.setdefault(x,[]).append(slot)
        m=slot+1; assert all(len(z)==2 for z in pos.values())
        key=min(tuple(sorted(tuple(sorted((f*u+s)%m for u in z)) for z in pos.values())) for s in range(m) for f in (1,-1))
        out[m,key]=out.get((m,key),0)+c
    return out
def mul(*ops):
    r=[((),R(1))]
    for o in ops: r=[(a+b,x*y) for a,x in r for b,y in o]
    return r
G=[(("G",),1)]; D=lambda i:[((i,),1)]; C=lambda i:[((i,"G"),1),(("G",i),-1)]; sc=lambda c,o:[(w,c*x) for w,x in o]
def xcomm(op,j,d=3):                          # sum_j [x_j,W_j]
    out=[]
    for w,c in op:
        for n,x in enumerate(w):
            rest=w[:n]+w[n+1:]
            if x=="G": out.append((w[:n]+("G",j,"G")+w[n+1:],-2*c))
            elif x==j: out.append((rest,-d*c))
            else: out.append((tuple(j if y==x else y for y in rest),-c))
    return out
A=lambda j:sc(R(1,2),mul(C(j),D(j))+mul(D(j),C(j))); J=lambda j:mul(D(j),C(j))+sc(-1,mul(C(j),D(j)))
f=tr(mul(C("i"),C("i"))); n=tr(sc(-1,mul(C("i"),D("i"),G,D("j"),C("j"))))
p=tr(sc(-1,mul(A("i"),A("j"),G))); q=tr(mul(J("i"),J("j"),G)); r=tr(mul(J("i"),G,A("j")))
ids=[tr(xcomm(mul(C(a),D(b),C(c)),"j")) for a,b,c in (("i","i","j"),("i","j","i"),("j","i","i"))]
keys=sorted(set().union(f,n,p,q,r,*ids)); vec=lambda o:sp.Matrix([o.get(k,0) for k in keys])
assert vec(n)-vec(p)-vec(q)/4-vec(r)==sp.zeros(len(keys),1); print("n = p + q/4 + r      : exact, no identity needed")
M=sp.Matrix.hstack(*[vec(o) for o in ids]); rhs=vec(f)-8*vec(p)-4*vec(r); x=sp.symbols("x0:3"); sol=sp.linsolve((M,rhs),*x)
assert sol!=sp.S.EmptySet; print("f = 8p + 4r          : exact, modulo sum_j tr[x_j,W_j]=0 with coefficients",list(sol)[0])
