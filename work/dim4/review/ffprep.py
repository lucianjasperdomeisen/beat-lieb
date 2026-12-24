# writes one certificate in the text format of ff.cpp, all numbers modulo p;  the tensor projections are built here from their description, not copied
import json, sys, itertools
from fractions import Fraction as Fr
from math import factorial
def proj(kind,d):
    n={'0':0,'1':1,'S2':2,'A2':2,'A3':3,'M3':3}[kind]; idx=list(itertools.product(range(d),repeat=n)); D=lambda a,b:int(a==b)
    if kind in('0','1'): return n,[[Fr(int(i==j)) for j in idx] for i in idx]
    if kind=='S2': return n,[[Fr(D(i,k)*D(j,l)+D(i,l)*D(j,k),2)-Fr(D(i,j)*D(k,l),d) for k,l in idx] for i,j in idx]
    if kind=='A2': return n,[[Fr(D(i,k)*D(j,l)-D(i,l)*D(j,k),2) for k,l in idx] for i,j in idx]
    def sgn(q): return 1 if q in((0,1,2),(1,2,0),(2,0,1)) else -1
    if kind=='A3': return n,[[Fr(sum(sgn(q)*all(i[a]==j[q[a]] for a in range(3)) for q in itertools.permutations(range(3))),6) for j in idx] for i in idx]
    # M3: x_ijk = sum_l eps_ljk b_il, b symmetric traceless.  Projection onto the span of these tensors
    assert d==3; eps=lambda a,b,c:(a-b)*(b-c)*(c-a)//2
    B=[]
    for a in range(3):
        for b in range(a+1,3): m=[[0]*3 for _ in range(3)]; m[a][b]=m[b][a]=1; B.append(m)
    B.append([[1,0,0],[0,-1,0],[0,0,0]]); B.append([[1,0,0],[0,1,0],[0,0,-2]])
    T=[[sum(eps(l,j,k)*b[i][l] for l in range(3)) for i,j,k in idx] for b in B]; g=[sum(x*x for x in t) for t in T]
    assert all(sum(x*y for x,y in zip(T[a],T[b]))==0 for a in range(5) for b in range(a))
    return n,[[sum(Fr(t[i]*t[j],h) for t,h in zip(T,g)) for j in range(27)] for i in range(27)]
def series(q):
    """w[k] with  sum_k q_k (d/ds)^k [exp(-s) F(1-exp(-s))] at s=0  =  sum_k w[k] F_k  for F(c) = sum F_k c^k"""
    N=len(q); ex=[Fr((-1)**i,factorial(i)) for i in range(N)]; c=[Fr(0)]+[-x for x in ex[1:]]; mul=lambda a,b:[sum(a[i]*b[k-i] for i in range(k+1)) for k in range(N)]; f=ex; w=[]
    for k in range(N): w.append(sum(Fr(q[i])*factorial(i)*f[i] for i in range(N))); f=mul(f,c)
    return w
def main(fn,p,scale):
    J=json.load(open(fn)); d=J.get('d',3); r=lambda x:(Fr(x).numerator%p)*pow(Fr(x).denominator%p,-1,p)%p; o=[d,len(J['p'])]+[r(x) for x in series(J['p'])]+[len(J['blocks'])]
    P={k:proj(k,d) for k in {B['type'] for B in J['blocks']}}
    for B in J['blocks']:
        n,M=P[B['type']]; sc=Fr(scale.get(B['type'],1)); o+=[int(B['form']=='V'),n,B['l'],B['r'] or 0]+[r(x*sc) for row in M for x in row]+[len(B['monomials'])]
        for t,f,e in B['monomials']: o+=[t]+f+[len(e)]+[x for y in e for x in y]
        o.append(len(B['rows']))
        for row in B['rows']: o.append(len(row)); [o.extend((int(i),r(x))) for i,x in row.items()]
        Z=B['Z']; k=len(Z); o+=[r(Z[max(i,j)][min(i,j)]) for i in range(k) for j in range(k)]
    o.append(len(J['identities']))
    for t,m,E,E0,c in J['identities']:
        o+=[int(t=='G'),m,len(E)]+[x for y in E for x in y]+[int(E0 is not None)]
        if E0 is not None: o+=[len(E0)]+[x for y in E0 for x in y]
        o.append(r(c))
    print(' '.join(map(str,o)))
if __name__=="__main__": main(sys.argv[1],int(sys.argv[2]),eval(sys.argv[3]) if len(sys.argv)>3 else {})
