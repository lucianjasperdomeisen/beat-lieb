# exact rational check: S_{1/2} - 2*tr[Y G Y^T] lies in the span of the operator identities, Y=sum_i [D_i,G] D_i  (alpha=1)
import sys; sys.argv=['x','9','noU']
import words as S
from fractions import Fraction as Fr
from collections import defaultdict
V,D,add=S.V,S.D,S.add; i,j=0,1
t=defaultdict(float)
for k,c in S.S0.items(): t[k]+=c
for k,c in S.w1.items(): t[k]+=.5*c
# Y G Y^T = - sum_ij C_i D_i G D_j C_j ,  C=-G V G  ->  -tr[G V_i G D_i G D_j G V_j G]; subtract 2*that
sq=defaultdict(float); add(sq,[(V(i),1),(D(i),1),(D(j),1),(V(j),2)],-1)
for k,c in sq.items(): t[k]-=2*c
rows=sorted(set(t)|{w for d in S.ids for w in d}); ix={w:n for n,w in enumerate(rows)}
piv={}                                   # exact Gaussian elimination over Q
def reduce(v):
    v=dict(v)
    while True:
        ks=[k for k in v if k in piv]
        if not ks: return v
        k=ks[0]; f=v[k]
        for a,b in piv[k].items():
            v[a]=v.get(a,0)-f*b
            if v[a]==0: del v[a]
for d in S.ids:
    v=reduce({ix[w]:Fr(c).limit_denominator(1000) for w,c in d.items() if c})
    if v:
        k=min(v); f=v[k]; v={a:b/f for a,b in v.items()}
        for q in list(piv):
            if k in piv[q]:
                g=piv[q][k]
                for a,b in v.items():
                    piv[q][a]=piv[q].get(a,0)-g*b
                    if piv[q][a]==0: del piv[q][a]
        piv[k]=v
r=reduce({ix[w]:Fr(c).limit_denominator(1000) for w,c in t.items() if c})
print("rank of identities:",len(piv)," remainder of S_{1/2}-2|Y G^{1/2}|^2:",r,"-> IDENTITY HOLDS EXACTLY" if not r else "-> FAILS")
