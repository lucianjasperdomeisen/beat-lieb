# damaged copies of a certificate: each must be rejected by ff
import json,copy,sys,subprocess
from fractions import Fraction as Fr
J=json.load(open(sys.argv[1])); P='536870909'
bad=[]
def run(J,name,scale='{}'):
    json.dump(J,open('bad.json','w')); t=subprocess.run([sys.executable,'-B','ffprep.py','bad.json',P,scale],capture_output=True,text=True).stdout; o=subprocess.run(['./ff',P,'8','5'],input=t,capture_output=True,text=True); bad.append(name) if (o.returncode==0)!=(name=='original') else None; print('%-46s'%name,'rejected' if o.returncode else 'ACCEPTED',o.stdout.split('difference=')[1].strip()[:60])
run(J,'original')
A=copy.deepcopy(J); A['p'][3]=str(Fr(A['p'][3])+Fr(1,10**4)); run(A,'one coefficient of q changed by 0.0001')
A=copy.deepcopy(J); b=A['blocks'][14]; b['Z'][3][1]=str(Fr(b['Z'][3][1])+Fr(1,10**9)); run(A,'one matrix entry changed by 1e-9')
A=copy.deepcopy(J); g=next(x for x in A['identities'] if x[0]=='G'); g[4]=str(Fr(g[4])*Fr(10**9+1,10**9)); run(A,'one gauge factor changed by 1e-9 (relative)')
A=copy.deepcopy(J); b=A['blocks'][0]; k=next(iter(b['rows'][0])); b['rows'][0][k]=str(Fr(b['rows'][0][k])+1); run(A,'one row no longer vanishes at V=0')
run(J,'traceless tensors with a wrong weight',"{'S2':'9/8'}")
assert not bad,bad
