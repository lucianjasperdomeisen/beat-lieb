# the conditions that are not part of the identity: orders, admissibility, form of the gauge and Euler terms, positivity of every matrix (LDL^T with ball arithmetic of FLINT), polynomials as printed in the paper
import json,sys
from fractions import Fraction as Fr
from flint import arb, arb_mat, fmpq, ctx
ctx.prec=600
def posdef(Z):
    n=len(Z); A=[[arb(fmpq(Fr(Z[max(i,j)][min(i,j)]).numerator,Fr(Z[max(i,j)][min(i,j)]).denominator)) for j in range(n)] for i in range(n)]; mn=None
    for k in range(n):
        if not A[k][k]>0: return False,None
        r=A[k][k]/arb(fmpq(Fr(Z[k][k]).numerator,Fr(Z[k][k]).denominator)); mn=r if mn is None or r<mn else mn
        for i in range(k+1,n):
            f=A[i][k]/A[k][k]
            for j in range(k+1,n): A[i][j]-=f*A[k][j]
    return True,float(mn.mid())
for fn in sys.argv[1:]:
    J=json.load(open(fn)); d=J.get('d',3); small=1.; sizes=[]
    assert set(J)<={'p','blocks','identities','d'}
    for B in J['blocks']:
        assert set(B)=={'type','form','l','r','monomials','rows','Z'} and B['type'] in(('0','1','S2','A2') if d==4 else ('0','1','S2','A2','A3','M3')); nf={'0':0,'1':1,'S2':2,'A2':2,'A3':3,'M3':3}[B['type']]
        for t,f,e in B['monomials']:
            k=len(f)+2*len(e); assert len(f)==nf and all(0<=g<=t for g in f+[x for y in e for x in y])
            assert (2*t+B['l']+B['r']>=k+1 and B['l'] in(0,1) and B['r'] in(0,1)) if B['form']=='uXu' else (B['form']=='V' and B['l']==0 and 2*t>=k)
        if nf<2 or B['type']=='S2':
            for row in B['rows']:
                s={}
                for i,x in row.items(): t,f,e=B['monomials'][int(i)]; s[t,len(f)+2*len(e)]=s.get((t,len(f)+2*len(e)),0)+Fr(x)
                assert not any(s.values())
        ok,mn=posdef(B['Z']); assert ok and len(B['Z'])==len(B['rows']); small=min(small,mn); sizes.append(len(B['Z']))
    nG=[0,0]; nE=0
    for t,m,E,E0,c in J['identities']:
        assert all(0<=x<m for y in E+(E0 or []) for x in y); Fr(c)
        if t=='G':
            if E0 is None: assert m>=len(E)+2; nG[0]+=1
            else: assert m==len(E)+1 and len(E0)==len(E); nG[1]+=1
        else: assert t=='E' and m>=len(E)+1 and len(E0)==len(E); nE+=1
    print(fn.split('/')[-1],'d =',d,' q =',[str(float(Fr(x))) for x in J['p']],'\n   blocks',len(sizes),'largest',max(sizes),' smallest pivot/diagonal %.1e'%small,' gauge terms alone/differences',nG,' Euler terms',nE,' all conditions hold')
