"""Floating-point tests of proof5.tex.  Nothing in the proof depends on this file.  Needs numpy.

    python3 -B test_mag.py        (about 20 s)

1. Sphere family: V = 4c/(1+|x|^2)^2 and A = t (left-invariant unit one-form on S^3 = SU(2)), pulled back to R^3.  Then c*kappa = 4l(l+1) - 4tm + t^2 + 3/4 with multiplicity 2l+1, and int V^(3/2) = 2 pi^2 c^(3/2).
2. Limit of the method: the largest value of sum exp(3/2 (1-kappa_j)) / int V^(3/2) for A = 0 in this family.
3. Constant field and V = (mu - w^2|x|^2)_+ : lower bound for N_A(V) from the exact spectrum of the oscillator in a constant field.
4. Random finite graphs with U(nu) phases, random V >= 0:  sum exp(-s kappa_j(A)) <= nu sum exp(-s kappa_j(0)),  while N_A <= nu N_0 fails."""
import numpy as np
C = 429/(1600*np.pi); Lcl = 1/(6*np.pi**2); vol = 2*np.pi**2

def sphere(t, nmax=300):                                           # c*kappa and multiplicities
    E = []; M = []
    for n in range(1, nmax+1):
        m = np.arange(-(n-1)/2, (n-1)/2+.5); E.append(n*n-.25-4*t*m+t*t); M.append(np.full(len(m), float(n)))
    E = np.concatenate(E); M = np.concatenate(M); o = np.argsort(E); return E[o], M[o]

def test_sphere():
    E0, M0 = sphere(0.); worst = 0
    for t in (0, .25, .5, 1, 1.5, 2, 3, 4, 6, 10, 20, 40):
        E, M = sphere(t); ok = E < 1e4; r = (np.cumsum(M)/(E**1.5*vol))[ok].max()
        q = max((M*np.exp(-s*E)).sum()/(M0*np.exp(-s*E0)).sum() for s in np.geomspace(1e-3, 20, 80)); worst = max(worst, r)
        assert r < C and q < 1+1e-12; print("   t = %5.2f   sup N_A/int V^1.5 = %.4f (%.3f L_cl)   largest ratio of the exponential sums = %.4f" % (t, r, r/Lcl, q))
    c = np.geomspace(.2, 200, 4001); g = np.array([(M0*np.exp(1.5*(1-E0/x))).sum()/(x**1.5*vol) for x in c]); i = g.argmax()
    print("   limit of the method: sup of sum exp(3/2(1-kappa))/int V^1.5 >= %.5f = %.4f L_cl (c = %.3f),  proved: %.5f = %.4f L_cl" % (g[i], g[i]/Lcl, c[i], C, C/Lcl)); assert g[i] < C

def test_oscillator():
    best = (0, 0, 0)
    for B in (0, .5, 1, 2, 5, 10, 30, 100):                        # w = 1:  (n1+1/2)(O-B) + (n2+1/2)(O+B) + 2n3+1 < mu,  O = sqrt(B^2+4)
        O = np.hypot(B, 2); mus = np.concatenate([np.geomspace(1.0001*(O+1), 40+3*O, 60)])
        for mu in mus:
            n3 = np.arange(int(mu)+1); N = 0
            for z in n3:
                n2 = np.arange(int(mu/(O+B))+2); x = (mu-(2*z+1)-(n2+.5)*(O+B))/(O-B)-.5; N += np.maximum(np.ceil(x-1e-12), 0).sum()
            r = N*8/(np.pi**2*mu**3); best = max(best, (r, B, mu)); assert r < C
    print("   largest lower bound for N_A(V)/int V^1.5: %.5f = %.3f L_cl at B/w = %g, mu/w = %.3f" % (best[0], best[0]/Lcl, best[1], best[2]))

def unitary(rng, nu):
    q, r = np.linalg.qr(rng.normal(size=(nu, nu))+1j*rng.normal(size=(nu, nu))); return q*(np.diag(r)/abs(np.diag(r)))

def test_graphs(trials=1500, seed=1):
    rng = np.random.default_rng(seed); worst = 0; more = one = 0; ex = None
    for k in range(trials):
        n = int(rng.integers(3, 9)); nu = int(rng.integers(1, 4)); W = np.triu(rng.exponential(size=(n, n))*(rng.random((n, n)) < .7), 1); W = W+W.T
        q = rng.exponential(size=n)*.3+1e-3; v = rng.exponential(size=n)**2*(rng.random(n) < .8); v[0] += .1
        T0 = np.diag(W.sum(1)+q)-W; TA = np.zeros((n*nu, n*nu), complex)
        for i in range(n):
            TA[i*nu:i*nu+nu, i*nu:i*nu+nu] = np.eye(nu)*(W[i].sum()+q[i])
            for j in range(i+1, n): U = unitary(rng, nu); TA[i*nu:i*nu+nu, j*nu:j*nu+nu] = -W[i, j]*U; TA[j*nu:j*nu+nu, i*nu:i*nu+nu] = -W[i, j]*U.conj().T
        s0 = np.sqrt(v); sA = np.repeat(s0, nu); inv = lambda K: 1/np.maximum(np.linalg.eigvalsh(K)[::-1], 1e-13)      # kappa from the eigenvalues 1/kappa of v^(1/2) T^-1 v^(1/2)
        k0 = inv(s0[:, None]*np.linalg.inv(T0)*s0); kA = inv(sA[:, None]*np.linalg.inv(TA)*sA)
        for s in np.geomspace(.01, 30, 25)/k0[0]: worst = max(worst, np.exp(-s*(kA-k0[0])).sum()/(nu*np.exp(-s*(k0-k0[0])).sum()))
        for lam in kA*(1+1e-9):
            if (kA < lam).sum() > nu*(k0 < lam).sum():
                more += 1; one += nu == 1
                if nu == 1 and not ex: ex = (n, int((kA < lam).sum()), int((k0 < lam).sum()))
                break
    assert worst <= 1+1e-9
    print("   %d random graphs: largest ratio of the exponential sums = %.6f (must be <= 1);  N_A > nu N_0 happens for some coupling in %d of them, in %d with nu = 1, e.g. with %d vertices N_A = %d, N_0 = %d" % (trials, worst, more, one, *ex))

if __name__ == "__main__":
    print("1, 2. sphere family"); test_sphere(); print("3. oscillator in a constant field"); test_oscillator(); print("4. finite graphs"); test_graphs(); print("ALL TESTS PASSED")
