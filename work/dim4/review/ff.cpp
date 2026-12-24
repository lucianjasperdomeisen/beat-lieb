// Second, independent check of the identity  q(Theta) r = Q + sum lambda G + Omega f.  Shares no code and no method with verify3.py:
// no words are expanded or brought to a normal form.  u -> random symmetric n x n matrix U over F_p, P_j -> random diagonal matrix D_j, X^* -> (-1)^(letters) X^T.
// The trace is invariant under rotations and reflections, so the identity between words must become an identity between numbers.
// Squares are computed as products of matrices, the gauge terms by the derivation d_j P_i = -delta_ij, d_j U = -2 U P_j U, summed over j=1..d,
// Omega by the derivation P -> -P/2, U -> U-U^2, and Theta^k as the k-th derivative along the flow P' = -P/2, U' = -U (sum P_a^2) U  (power series in s).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <string>
#include <iostream>
using namespace std; typedef uint64_t u64; typedef vector<u64> Mat; static u64 p; static int n, d;
static u64 rs=88172645463325252ULL; static u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs%p; }
static u64 pw(u64 a,u64 e){ u64 r=1; while(e){ if(e&1) r=r*a%p; a=a*a%p; e>>=1;} return r; }
static Mat mul(const Mat&A,const Mat&B){ Mat C(n*n,0); for(int i=0;i<n;i++) for(int j=0;j<n;j++){ u64 s=0; for(int k=0;k<n;k++) s+=A[i*n+k]*B[k*n+j]; C[i*n+j]=s%p;} return C; }
static u64 tr(const Mat&A){ u64 s=0; for(int i=0;i<n;i++) s+=A[i*n+i]; return s%p; }
static u64 trT(const Mat&A,const Mat&B){ u64 s=0; for(int i=0;i<n*n;i++) s=(s+A[i]*B[i])%p; return s; }          // tr A B^T
static void axpy(Mat&A,u64 c,const Mat&B){ for(int i=0;i<n*n;i++) A[i]=(A[i]+c*B[i])%p; }
static void lmul(const vector<u64>&v,Mat&A){ for(int i=0;i<n;i++) for(int j=0;j<n;j++) A[i*n+j]=A[i*n+j]*v[i]%p; }  // diag(v) A
static void rmul(Mat&A,const vector<u64>&v){ for(int i=0;i<n;i++) for(int j=0;j<n;j++) A[i*n+j]=A[i*n+j]*v[j]%p; }  // A diag(v)
static Mat U; static vector<vector<u64>> D; static Mat Id(){ Mat A(n*n,0); for(int i=0;i<n;i++) A[i*n+i]=1; return A; }
struct Mono{ int t; vector<int> fr; vector<pair<int,int>> pr; };
static int rd(){ int x; if(scanf("%d",&x)!=1){ puts("read error"); exit(2);} return x; }
static u64 ru(){ unsigned long long x; if(scanf("%llu",&x)!=1){ puts("read error"); exit(2);} return x; }
// X_I = p_0 U p_1 U ... U p_t, the internal indices summed over 1..d
static Mat mono(const Mono&M,const vector<int>&I,const Mat&U0){
  int e=M.pr.size(); Mat R(n*n,0); vector<int> ix(e,0);
  while(true){ vector<vector<u64>> g(M.t+1,vector<u64>(n,1)); auto put=[&](int gap,int j){ for(int a=0;a<n;a++) g[gap][a]=g[gap][a]*D[j][a]%p; };
    for(size_t i=0;i<I.size();i++) put(M.fr[i],I[i]); for(int i=0;i<e;i++){ put(M.pr[i].first,ix[i]); put(M.pr[i].second,ix[i]); }
    Mat A=Id(); rmul(A,g[0]); for(int i=1;i<=M.t;i++){ A=mul(A,U0); rmul(A,g[i]); } axpy(R,1,A);
    int k=0; while(k<e && ++ix[k]==d) ix[k++]=0; if(k==e) break; }
  return R; }
// derivative of the cyclic word (m;E) under a derivation; mode 0: Omega.  mode 1: sum_j d_j of the word with one more free letter P_j in gap 0
static u64 deriv(int m,const vector<pair<int,int>>&E,int mode){
  int e=E.size(); u64 tot=0, half=(p+1)/2, two=p-2; Mat U2=mul(U,U);
  for(int j=0;j<(mode?d:1);j++){ Mat dU(n*n,0); if(mode){ Mat A=U; rmul(A,D[j]); A=mul(A,U); axpy(dU,two,A);} else { dU=U; axpy(dU,p-1,U2);} vector<int> ix(e,0);
    while(true){ vector<vector<int>> L(m); if(mode) L[0].push_back(j); for(int i=0;i<e;i++){ L[E[i].first].push_back(ix[i]); L[E[i].second].push_back(ix[i]); }
      Mat A=Id(), B(n*n,0);
      for(int g=0;g<m;g++){ vector<u64> v(n,1), w(n,0); for(int a:L[g]) for(int x=0;x<n;x++) v[x]=v[x]*D[a][x]%p;
        if(mode){ for(size_t q=0;q<L[g].size();q++) if(L[g][q]==j){ vector<u64> z(n,p-1); for(size_t s=0;s<L[g].size();s++) if(s!=q) for(int x=0;x<n;x++) z[x]=z[x]*D[L[g][s]][x]%p; for(int x=0;x<n;x++) w[x]=(w[x]+z[x])%p; } }
        else { u64 c=(p-half)*(u64)L[g].size()%p; for(int x=0;x<n;x++) w[x]=c*v[x]%p; }
        Mat A1=A,A2=A; rmul(A1,w); rmul(B,v); axpy(B,1,A1); rmul(A2,v); A=A2; Mat C=mul(A,dU); B=mul(B,U); axpy(B,1,C); A=mul(A,U); }
      tot=(tot+tr(B))%p; int k=0; while(k<e && ++ix[k]==d) ix[k++]=0; if(k==e) break; } }
  return tot; }
int main(int argc,char**argv){ p=strtoull(argv[1],0,10); n=atoi(argv[2]); rs+=strtoull(argv[3],0,10)*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rnd(); d=rd();
  U.assign(n*n,0); for(int i=0;i<n;i++) for(int j=0;j<=i;j++) U[i*n+j]=U[j*n+i]=rnd(); D.assign(d,vector<u64>(n)); for(auto&v:D) for(auto&x:v) x=rnd();
  // LHS: sum_k q_k (d/ds)^k tr(r)(s): r(s) = exp(-s) sum_{k,l} c(s)^(k+l) sum_j tr(D_j M_k D_j M_l - D_j^2 M_k M_l), M_k = (-1)^k U (S U)^k, c = 1-exp(-s); the file gives w[k] = coefficient for c^k
  int K=rd(); vector<u64> w(K); for(auto&x:w) x=ru(); vector<u64> S(n,0); for(auto&v:D) for(int x=0;x<n;x++) S[x]=(S[x]+v[x]*v[x])%p;
  vector<Mat> M(K); M[0]=U; for(int k=1;k<K;k++){ Mat A=M[k-1]; rmul(A,S); A=mul(A,U); M[k].assign(n*n,0); axpy(M[k],p-1,A); }
  u64 lhs=0; for(int k=0;k<K;k++) for(int l=0;k+l<K;l++){ u64 a=0; for(auto&v:D){ Mat A=M[k]; lmul(v,A); rmul(A,v); a=(a+tr(mul(A,M[l])))%p; Mat B=mul(M[k],M[l]); lmul(v,B); lmul(v,B); a=(a+p-tr(B))%p; } lhs=(lhs+w[k+l]*a)%p; }
  Mat U2=mul(U,U), Amid=U; axpy(Amid,p-1,U2); for(auto&v:D){ Mat A=U; rmul(A,v); rmul(A,v); axpy(Amid,1,mul(A,U)); }
  Mat Udiag(n*n,0); for(int i=0;i<n;i++) Udiag[i*n+i]=rnd();
  int nb=rd(); u64 Q=0; bool ok2=true;
  for(int b=0;b<nb;b++){ int form=rd(), nf=rd(), l=rd(), r=rd(); int N=1; for(int i=0;i<nf;i++) N*=d; vector<u64> Pi(N*N); for(auto&x:Pi) x=ru();
    int nm=rd(); vector<Mono> mo(nm); for(auto&m:mo){ m.t=rd(); m.fr.resize(nf); for(auto&x:m.fr) x=rd(); m.pr.resize(rd()); for(auto&x:m.pr){ x.first=rd(); x.second=rd(); } }
    int nr=rd(); vector<vector<pair<int,u64>>> rows(nr); for(auto&R:rows){ R.resize(rd()); for(auto&x:R){ x.first=rd(); x.second=ru(); } } vector<u64> Z(nr*nr); for(auto&x:Z) x=ru();
    auto build=[&](const Mat&U0){ vector<vector<Mat>> X(nr,vector<Mat>(N,Mat(n*n,0))); for(int I=0;I<N;I++){ vector<int> ii(nf); int q=I; for(int i=nf-1;i>=0;i--){ ii[i]=q%d; q/=d; } vector<Mat> xm(nm); for(int m=0;m<nm;m++) xm[m]=mono(mo[m],ii,U0); for(int a=0;a<nr;a++) for(auto&x:rows[a]) axpy(X[a][I],x.second,xm[x.first]); } return X; };
    auto X=build(U); { auto Y=build(Udiag); for(int a=0;a<nr;a++) for(int I=0;I<N;I++){ Mat W(n*n,0); for(int J=0;J<N;J++) if(Pi[I*N+J]) axpy(W,Pi[I*N+J],Y[a][J]); for(auto x:W) if(x) ok2=false; } }
    u64 sg=nf%2?p-1:1, q=0;
    for(int I=0;I<N;I++){ vector<Mat> PX(nr,Mat(n*n,0)); for(int a=0;a<nr;a++) for(int J=0;J<N;J++) if(Pi[I*N+J]) axpy(PX[a],Pi[I*N+J],X[a][J]);
      for(int a=0;a<nr;a++){ Mat Y(n*n,0); for(int c=0;c<nr;c++) if(Z[a*nr+c]) axpy(Y,Z[a*nr+c],PX[c]); Mat L=X[a][I]; if(form==1) L=mul(L,Amid); else { if(l) L=mul(U,L); if(r) L=mul(L,U); } q=(q+trT(L,Y))%p; } }
    Q=(Q+sg*q)%p; }
  int ni=rd(); u64 G=0,O=0; for(int i=0;i<ni;i++){ int kind=rd(), m=rd(); vector<pair<int,int>> E(rd()); for(auto&x:E){ x.first=rd(); x.second=rd(); } int has=rd(); vector<pair<int,int>> F; if(has){ F.resize(rd()); for(auto&x:F){ x.first=rd(); x.second=rd(); } } u64 c=ru();
    u64 v=deriv(m,E,kind); if(has) v=(v+p-deriv(m,F,kind))%p; if(kind) G=(G+c*v)%p; else O=(O+c*v)%p; }
  u64 diff=(lhs+3*p-Q-G-O)%p;
  printf("p=%llu n=%d  lhs=%llu  squares=%llu  gauge=%llu  euler=%llu  difference=%llu  rows vanish at V=0: %s\n",(unsigned long long)p,n,(unsigned long long)lhs,(unsigned long long)Q,(unsigned long long)G,(unsigned long long)O,(unsigned long long)diff,ok2?"yes":"NO"); return diff||!ok2; }
