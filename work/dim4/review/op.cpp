// End-to-end test in d dimensions with real operators.  Potential = N x N matrix V coupling plane waves with momenta D_a in the plane of directions 1,2 (N=2: on a line).
// For each p: G(p) = (diag |p+D_a|^2 + al(V+del) + E)^-1, P_j = i (p_j+D_aj)/sqrt E, trace = int d^dp/(2pi)^d tr.  Computes
//   A = int dE/E tau_E(Q)   with Q = the squares of a certificate, evaluated as products of matrices (V-form: middle factor (al/E) u (V+del) u)
//   B = 1/2 int_{al del}^infty F dE = int dE/E (E/2) sum_j tr |[d_j,G]|^2
// N=2: p=(p1, rho e), d^dp = |S^(d-2)| rho^(d-2) drho dp1.  N=3: p=(p1,p2,rho e), |S^(d-3)| rho^(d-3).  Trapezoidal rule after p = c sinh.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <utility>
using namespace std; typedef vector<double> Mat; static int N,d; static const double PI=M_PI;
static inline void mul(const double*A,const double*B,double*C){ for(int i=0;i<N;i++) for(int j=0;j<N;j++){ double s=0; for(int k=0;k<N;k++) s+=A[i*N+k]*B[k*N+j]; C[i*N+j]=s; } }
static bool inv(const double*A,double*B){ double M[9][18]; for(int i=0;i<N;i++) for(int j=0;j<N;j++){ M[i][j]=A[i*N+j]; M[i][N+j]=i==j; } for(int c=0;c<N;c++){ int q=c; for(int i=c;i<N;i++) if(fabs(M[i][c])>fabs(M[q][c])) q=i; for(int j=0;j<2*N;j++) swap(M[c][j],M[q][j]); double f=1/M[c][c]; for(int j=0;j<2*N;j++) M[c][j]*=f; for(int i=0;i<N;i++) if(i!=c){ double g=M[i][c]; for(int j=0;j<2*N;j++) M[i][j]-=g*M[c][j]; } } for(int i=0;i<N;i++) for(int j=0;j<N;j++) B[i*N+j]=M[i][N+j]; return true; }
struct Mono{ int t; vector<int> fr; vector<pair<int,int>> pr; };
struct Block{ int form,nf,l,r,nm,nr; vector<double> Pi; vector<Mono> mo; vector<vector<pair<int,double>>> rows; vector<double> Z; };
static int rd(FILE*f){ int x; if(fscanf(f,"%d",&x)!=1) exit(2); return x; } static double rf(FILE*f){ double x; if(fscanf(f,"%lf",&x)!=1) exit(3); return x; }
static double R[4][3];                                             // P_j = i R_j ; directions 3.. : only the one along p_perp is nonzero
static int da;                                                    // number of directions with P != 0
static void mono(const Mono&M,const int*I,const double*U,double*out){ int e=M.pr.size(); int ix[8]={0}; for(int i=0;i<N*N;i++) out[i]=0; double sg=e%2?-1:1;
  while(true){ double g[8][3]; for(int a=0;a<=M.t;a++) for(int x=0;x<N;x++) g[a][x]=1; for(size_t i=0;i<M.fr.size();i++) for(int x=0;x<N;x++) g[M.fr[i]][x]*=R[I[i]][x]; for(int i=0;i<e;i++) for(int x=0;x<N;x++){ g[M.pr[i].first][x]*=R[ix[i]][x]; g[M.pr[i].second][x]*=R[ix[i]][x]; }
    double A[9]={0},B[9]; for(int i=0;i<N;i++) A[i*N+i]=g[0][i]; for(int q=1;q<=M.t;q++){ mul(A,U,B); for(int i=0;i<N;i++) for(int j=0;j<N;j++) A[i*N+j]=B[i*N+j]*g[q][j]; } for(int i=0;i<N*N;i++) out[i]+=sg*A[i];
    int k=0; while(k<e && ++ix[k]==da) ix[k++]=0; if(k==e) break; } }
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); d=rd(f); int nb=rd(f); vector<Block> bl(nb);
  for(auto&b:bl){ b.form=rd(f); b.nf=rd(f); b.l=rd(f); b.r=rd(f); int n=1; for(int i=0;i<b.nf;i++) n*=d; b.Pi.resize(n*n); for(auto&x:b.Pi) x=rf(f); b.nm=rd(f); b.mo.resize(b.nm); for(auto&m:b.mo){ m.t=rd(f); m.fr.resize(b.nf); for(auto&x:m.fr) x=rd(f); m.pr.resize(rd(f)); for(auto&x:m.pr){ x.first=rd(f); x.second=rd(f);} } b.nr=rd(f); b.rows.resize(b.nr); for(auto&q:b.rows){ q.resize(rd(f)); for(auto&x:q){ x.first=rd(f); x.second=rf(f);} } b.Z.resize(b.nr*b.nr); for(auto&x:b.Z) x=rf(f); }
  fclose(f); f=fopen(v[2],"r"); N=rd(f); double al=rf(f), del=rf(f); vector<double> V(N*N), D(2*N); for(auto&x:V) x=rf(f); for(auto&x:D) x=rf(f); fclose(f);   // D: x coordinates, then y coordinates
  double hs=atof(v[3]), ha=atof(v[4]), hb=atof(v[5]); double smin=-atof(v[6]), smax=atof(v[7]), amax=atof(v[8]); int cx=N==2?1:2, perp=d-cx; da=cx+1; double sph=2*pow(PI,perp/2.)/tgamma(perp/2.)/2;   // rho over the whole line: half
  double shift=atof(v[9]); double SQ=0,SF=0; vector<double> per(nb,0);
  for(double s=smin+shift*hs;s<=smax;s+=hs){ double E=exp(s), sE=sqrt(E), cc=0.7*sqrt(E+al*del+0.3); double TQ=0,TF=0; vector<double> pb(nb,0);
    int na=amax/ha, nbb=amax/hb;
    for(int i1=-na;i1<=na;i1++) for(int i2=(cx==2?-na:0);i2<=(cx==2?na:0);i2++) for(int i3=0;i3<=nbb;i3++){
      double a1=(i1+shift)*ha,p1=cc*sinh(a1),w=ha*cc*cosh(a1),p2=0; if(cx==2){ double a2=(i2+shift)*ha; p2=cc*sinh(a2); w*=ha*cc*cosh(a2);} double b=(i3+0.5)*hb, rho=cc*sinh(b); w*=2*hb*cc*cosh(b)*sph*pow(rho,perp-1)/pow(2*PI,d);
      double H[9],G[9],U[9]; for(int x=0;x<N;x++){ double q1=p1+D[x], q2=p2+D[N+x]; R[0][x]=q1/sE; if(cx==2) R[1][x]=q2/sE; R[cx][x]=rho/sE; for(int y=0;y<N;y++) H[x*N+y]=al*V[x*N+y]+(x==y?q1*q1+(cx==2?q2*q2:0)+rho*rho+al*del+E:0); }
      inv(H,G); for(int i=0;i<N*N;i++) U[i]=E*G[i];
      double F=0; for(int j=0;j<da;j++) for(int x=0;x<N;x++) for(int y=0;y<N;y++){ double z=sE*(R[j][x]-R[j][y])*G[x*N+y]; F+=z*z; } TF+=w*E/2*F;
      double Vd[9],t1[9],Am[9]; for(int x=0;x<N;x++) for(int y=0;y<N;y++) Vd[x*N+y]=V[x*N+y]+(x==y?del:0); mul(U,Vd,t1); mul(t1,U,Am); for(int i=0;i<N*N;i++) Am[i]*=al/E;
      for(int q=0;q<nb;q++){ Block&B=bl[q]; int nI=1; for(int i=0;i<B.nf;i++) nI*=da; int full=1; for(int i=0;i<B.nf;i++) full*=d; static double X[64][27][9]; static double xm[64][9]; vector<int> id(nI);
        for(int I=0;I<nI;I++){ int ii[3]={0},z=I,pos=0; for(int i=B.nf-1;i>=0;i--){ ii[i]=z%da; z/=da; } for(int i=0;i<B.nf;i++) pos=pos*d+ii[i]; id[I]=pos; for(int m=0;m<B.nm;m++) mono(B.mo[m],ii,U,xm[m]); for(int a=0;a<B.nr;a++){ for(int i=0;i<N*N;i++) X[a][I][i]=0; for(auto&x:B.rows[a]) for(int i=0;i<N*N;i++) X[a][I][i]+=x.second*xm[x.first][i]; } }
        double val=0; for(int I=0;I<nI;I++) for(int a=0;a<B.nr;a++){ double L[9],T[9],Y[9]={0}; for(int J=0;J<nI;J++){ double pi=B.Pi[id[I]*full+id[J]]; if(pi) for(int e=0;e<B.nr;e++){ double z=pi*B.Z[a*B.nr+e]; for(int i=0;i<N*N;i++) Y[i]+=z*X[e][J][i]; } }
          for(int i=0;i<N*N;i++) L[i]=X[a][I][i]; if(B.form){ mul(L,Am,T); for(int i=0;i<N*N;i++) L[i]=T[i]; } else { if(B.l){ mul(U,L,T); for(int i=0;i<N*N;i++) L[i]=T[i]; } if(B.r){ mul(L,U,T); for(int i=0;i<N*N;i++) L[i]=T[i]; } } for(int i=0;i<N*N;i++) val+=L[i]*Y[i]; }
        pb[q]+=w*val; TQ+=w*val; } }
    SQ+=hs*TQ; SF+=hs*TF; for(int q=0;q<nb;q++) per[q]+=hs*pb[q]; }
  printf("%.12g %.12g\n",SQ,SF); double mn=1e300; for(double x:per) mn=min(mn,x); fprintf(stderr,"smallest block integral %.3g\n",mn); }
