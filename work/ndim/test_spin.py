"""Numerical test (floating point, NOT a proof) of Theorem 3 of proof4.tex on exactly solvable matrix-valued potentials that are not radial and do not commute.
S^3 = SU(2), G = C^(2s+1) with spin matrices S.  V(x) = 4/(1+|x|^2)^2 M(w(x)),  M(w) = D(w) M0 D(w)^(-1),  w(x) = stereographic projection, M0 = diag(weights of S_3) >= 0.
psi = D(w) phi turns -Laplace_{S^3} = 4 L^2 into 4 J^2, J = L+S, and M(w) into the constant M0.  So the numbers 1/kappa are the eigenvalues of
   M0^(1/2) (4 J^2 + 3/4)^(-1) M0^(1/2)   on  l x s,  l = 0, 1/2, 1, ...,  each with multiplicity 2l+1  (finite blocks: J_3 is conserved).
Weyl limit of P:  (1/4 pi) int tr V^(3/2) = (pi/2) tr M0^(3/2).
Checked for all alpha on a grid:  p1(theta)R >= 0, p2(theta)R >= 0, theta R >= 0, P <= Weyl limit, L <= (2/3) alpha^(3/2) Weyl.  Run time: a few seconds."""
import numpy as np
from numpy.polynomial import polynomial as Po
p1 = [1, -1.01452, -.01086, .45596, -.19161, .02296, -.000157]; p2 = [-1, -.0743, 5.1667, 2.3119, 1.1307, -.0041, -.0542]
def Q(p):                                             # p(theta)rho = p0 rho + x Q(t), t = x/(1+x)
    q = np.array([0, .5, -1.]); tot = p[1]*q
    for c in p[2:]: q = Po.polyadd(q, Po.polymul([0, 1, -1], Po.polyder(q))); tot = Po.polyadd(tot, c*q)
    return tot
ell = lambda x: np.where(x < 1e-3, x*x/2-x**3/3+x**4/4, x-np.log1p(x))
def app(p, q, x): t = x/(1+x); return p[0]*(x*t-1.5*ell(x))+x*Po.polyval(t, q)
def jplus(l): m = np.arange(-l, l+.5); return np.diag(np.sqrt(l*(l+1)-m[:-1]*(m[:-1]+1)), -1)      # basis ordered m = -l..l
def spectrum(s, M0, n):                               # eigenvalues 1/kappa for l = (n-1)/2, multiplicity n
    l = (n-1)/2; a, b = n, int(2*s+1); ml = np.arange(-l, l+.5); ms = np.arange(-s, s+.5); out = []
    lp, sp = jplus(l), jplus(s); w = np.sqrt(M0)
    for J3 in np.arange(-(l+s), l+s+.5):              # block J_3 = J3: states (ml, ms = J3-ml)
        k = [j for j in range(b) if abs(J3-ms[j]) <= l+1e-9]; ii = [int(round(J3-ms[j]+l)) for j in k]; N = len(k); H = np.zeros((N, N))
        for x in range(N): H[x, x] = l*(l+1)+s*(s+1)+2*ml[ii[x]]*ms[k[x]]
        for x in range(N-1):                          # L_+ S_- + L_- S_+
            y = x+1; H[x, y] = H[y, x] = lp[ii[x], ii[y]]*sp[k[y], k[x]]
        G = np.linalg.inv(4*H+.75*np.eye(N)); K = w[k][:, None]*G*w[k][None]; e = np.linalg.eigvalsh(K); out += [v for v in e if v > 1e-14]
    return np.array(out)
def run(name, s, M0, NM=90, sp=None):
    M0 = np.array(M0, float); sp = sp or [(n, spectrum(s, M0, n)) for n in range(1, NM+1)]; weyl = np.pi/2*(M0**1.5).sum(); top = max(e.max() for _, e in sp)
    al = np.geomspace(.05, 60, 60)/top; qs = [Q(p) for p in (p1, p2)]
    def S(f):                                         # sum over n with the tail extrapolated: terms ~ n^-2 (a + b/n + c/n^2 + ...)
        T = np.array([[n*f(a*e).sum() for n, e in sp] for a in al]); nn = np.arange(1, NM+1); k = slice(NM-30, None)
        B = np.stack([nn[k]**-float(q) for q in range(2, 7)], 1); c = np.linalg.lstsq(B, T[:, k].T, rcond=None)[0]
        far = np.arange(NM+1, 400001, dtype=float); tail = np.array([(far**-q).sum()+(400000.5**(1-q)/(q-1)) for q in range(2, 7)]); return T.sum(1)+c.T@tail
    R = S(lambda x: x*x/(1+x)-1.5*ell(x)); r = [S(lambda x: app(p, q, x))/R for p, q in zip((p1, p2), qs)]; th = S(lambda x: app([0, 1.], np.array([0, .5, -1.]), x))/R
    P = S(lambda x: x*x/(1+x))/al**1.5; L = S(ell)/al**1.5
    print(f"{name:34s} min p1 {r[0].min():+.5f}  p2 {r[1].min():+.5f}  theta {th.min():+.5f}   max P/Weyl {P.max()/weyl:.5f}   max L/bound {(L/(weyl*2/3)).max():.5f}")
if __name__ == '__main__':
    run("scalar control (s=0)", 0, [1])
    # V = 4/(1+|x|^2)^2 w w^T, w in S^3 in R^4 (example in proof4.tex): 1/kappa = (1/(n^2-1/4) + 1/(n^2-9/4))/2, multiplicity n^2 (here: n equal eigenvalues, each n times)
    f = lambda n: ((n+1)/(2*n)/((n+1)**2-.25)+(n-1)/(2*n)/((n-1)**2-.25)); assert all(abs(f(n)-(1/(n*n-.25)+1/(n*n-2.25))/2) < 1e-15 for n in range(1, 99))
    # the same numbers from the spin blocks: average over the spin 1/2 states of (4J^2+3/4)^(-1)
    assert all(abs(f(n)-sum(spectrum(.5, np.array([0., 1.]), n))/n) < 1e-12 for n in range(1, 30))
    run("projection on w in R^4", 0, [1], sp=[(n, np.full(n, f(n))) for n in range(1, 91)])
    run("spin 1/2, rank one", .5, [0, 1]); run("spin 1/2, weights 1, 0.3", .5, [.3, 1])
    run("spin 1, rank one (highest)", 1, [0, 0, 1]); run("spin 1, rank one (middle)", 1, [0, 1, 0]); run("spin 1, rank two", 1, [1, 0, 1])
    run("spin 2, rank one (highest)", 2, [0, 0, 0, 0, 1]); run("spin 2, weights 0,1,2,3,4", 2, [0, 1, 2, 3, 4]); run("spin 3, rank one (middle)", 3, [0, 0, 0, 1, 0, 0, 0])
