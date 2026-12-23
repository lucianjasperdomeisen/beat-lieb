# matcheck3.py uses the matrix routines and tensor kernels of this file. The rest belongs to an earlier version of the paper (proof2.tex, not in this repository).
"""Independent check of identity (5.3) of proof2.tex on random matrices modulo primes.
No word expansion, no canonical forms, nothing imported from verify2.py.
Model: P_1,P_2,P_3 commuting real antisymmetric d x d matrices (block diagonal xi_j^(k) * [[0,-1],[1,0]]), u a random symmetric matrix.  Everything mod p.
Then tr of cyclic words has exactly the symmetries used in the paper (rotation, reflection, [P_i,P_j]=0) and (5.3) must hold for the traces."""
import json, sys, itertools, random
from fractions import Fraction as Fr
import numpy as np

def mm(A, B, p):                                   # matrix product mod p (p < 2^30), safe for long sums
    hi, lo = A >> 15, A & 32767
    return (((hi @ B) % p) * 32768 + (lo @ B) % p) % p

def mod(x, p):
    x = Fr(x); return x.numerator % p * pow(x.denominator % p, -1, p) % p

class Jet:                                         # polynomial in eps with matrix coefficients, truncated
    def __init__(s, c): s.c = c
def jmul(A, B, p, K):
    out = []
    for k in range(K+1):
        t = 0
        for i in range(k+1):
            if i < len(A) and k-i < len(B) and A[i] is not None and B[k-i] is not None: t = t + mm(A[i], B[k-i], p)
        out.append(t % p if not isinstance(t, int) else np.zeros_like(A[0]))
    return out

def run(fn, d, p, seed):
    rng = np.random.default_rng(seed); J = json.load(open(fn)); a, b = J['a'], J['b']; Id = np.eye(d, dtype=np.int64)
    xi = rng.integers(0, p, size=(3, d//2)); P = []
    for j in range(3):
        M = np.zeros((d, d), dtype=np.int64)
        for k in range(d//2): M[2*k, 2*k+1] = (-xi[j, k]) % p; M[2*k+1, 2*k] = xi[j, k]
        P.append(M)
    S = rng.integers(0, p, size=(d, d)); u = (S+S.T) % p
    mul = lambda A, B: mm(A, B, p)
    for i in range(3):
        for j in range(3): assert ((mul(P[i], P[j])-mul(P[j], P[i])) % p == 0).all()
    Q = sum(mul(P[j], P[j]) for j in range(3)) % p
    tr = lambda A: int(np.trace(A) % p)
    half = pow(2, -1, p)
    # ---- left side: Theta = derivation P -> -P/2, u -> -u Q u.   Flow to second order in s.
    u1 = (-mul(mul(u, Q), u)) % p                                   # u'
    # Q' = -Q ;  u'' = -(u'Qu + u Q' u + u Q u')
    u2 = (-(mul(mul(u1, Q), u)-mul(mul(u, Q), u)+mul(mul(u, Q), u1))) % p
    Pj = [[P[j], (-P[j]*half) % p, P[j]*pow(8, -1, p) % p] for j in range(3)]     # exp(-s/2) P
    uj = [u, u1, u2*half % p]
    tot = [0, 0, 0]
    for j in range(3):
        A = jmul(Pj[j], uj, p, 2); w1 = jmul(A, A, p, 2); w2 = jmul(jmul(Pj[j], Pj[j], p, 2), jmul(uj, uj, p, 2), p, 2)
        for k in range(3): tot[k] = (tot[k]+tr(w1[k])-tr(w2[k])) % p
    r0, r1, r2 = tot[0], tot[1], 2*tot[2] % p
    lhs = (r2+mod(a, p)*r1+mod(b, p)*r0) % p
    # ---- squares
    def monomial(t, free, pairs, I):
        out = np.zeros((d, d), dtype=np.int64)
        for K in itertools.product(range(3), repeat=len(pairs)):
            gaps = [[] for _ in range(t+1)]
            for g, i in zip(free, I): gaps[g].append(i)
            for (g, h), k in zip(pairs, K): gaps[g].append(k); gaps[h].append(k)
            M = Id
            for g in range(t+1):
                for i in gaps[g]: M = mul(M, P[i])
                if g < t: M = mul(M, u)
            out = (out+M) % p
        return out
    KER = kernels()
    middle_V = (u-mul(u, u)+mul(mul(u, Q), u)) % p
    sq = 0
    for B in J['blocks']:
        n, K = KER[B['type']]; idx = list(itertools.product(range(3), repeat=n)); mons = B['monomials']
        X = np.array([[monomial(t, f, e, I) for I in idx] for t, f, e in mons])          # mons x I x d x d
        KK = np.array([[mod(K[i][j], p) for j in range(len(idx))] for i in range(len(idx))], dtype=np.int64)
        N, nI = len(mons), len(idx)
        KX = mm(KK, X.transpose(1, 0, 2, 3).reshape(nI, -1), p).reshape(nI, N, d, d).transpose(1, 0, 2, 3)
        def sandwich(M):
            if B['form'] == 'V': M = mm(M.reshape(-1, d), middle_V, p).reshape(M.shape)
            elif B['r']: M = mm(M.reshape(-1, d), u, p).reshape(M.shape)
            if B['l']: M = np.array([[mul(u, M[i, j]) for j in range(nI)] for i in range(N)])
            return M
        L = sandwich(KX).reshape(N, -1); R = X.reshape(N, -1)
        G = mm(L, R.T, p)                                                                  # G_ij = sum_I tr( u^l (K X^i)_I A (X^j_I)^T )
        n0 = len(B['rows']); C = np.zeros((n0, N), dtype=np.int64)
        for k, row in enumerate(B['rows']):
            for i, x in row.items(): C[k, int(i)] = mod(x, p)
        Z = np.zeros((n0, n0), dtype=np.int64)
        for i in range(n0):
            for j in range(i+1): Z[i, j] = Z[j, i] = mod(B['Z'][i][j], p)
        W = mm(mm(C.T, Z, p), C, p); sq = (sq+int(((W*G) % p).sum() % p)) % p
    # ---- identities: derivations applied factor by factor
    def word_derivation(m, E, extra, dP, du):
        """trace of the derivative of the product  p_0 u p_1 u ... p_{m-1} u ; extra = index of one more letter in gap 0 or None;  dP[i], du = images of P_i and u"""
        tot = 0
        for K in itertools.product(range(3), repeat=len(E)):
            fac = []
            gaps = [[] for _ in range(m)]
            if extra is not None: gaps[0].append(extra)
            for (g, h), k in zip(E, K): gaps[g].append(k); gaps[h].append(k)
            for g in range(m): fac += [(P[i], dP[i]) for i in gaps[g]]+[(u, du)]
            M0, M1 = Id, np.zeros((d, d), dtype=np.int64)
            for f0, f1 in fac: M0, M1 = mul(M0, f0), (mul(M1, f0)+mul(M0, f1)) % p
            tot = (tot+tr(M1)) % p
        return tot
    zero = np.zeros((d, d), dtype=np.int64)
    def G_(m, E):
        s = 0
        for j in range(3): s += word_derivation(m, E, j, [(-Id) % p if i == j else zero for i in range(3)], (-2*mul(mul(u, P[j]), u)) % p)
        return s % p
    dPE = [(-P[i]*half) % p for i in range(3)]; duE = (u-mul(u, u)) % p
    ident = 0
    for t, m, E, E0, c in J['identities']:
        if t == 'G':
            if E0 is None: assert m >= len(E)+2; v = G_(m, E)
            else: assert m == len(E)+1 == len(E0)+1; v = G_(m, E)-G_(m, E0)
        else: assert t == 'E' and m >= len(E)+1 and len(E) == len(E0); v = word_derivation(m, E, None, dPE, duE)-word_derivation(m, E0, None, dPE, duE)
        ident = (ident+mod(c, p)*(v % p)) % p
    return lhs, sq, ident, (lhs-sq-ident) % p

def kernels():
    """tensor kernels, built here from the projections themselves (not from pairings), with the normalisation of the certificate fixed by comparison in kernel_check"""
    F = Fr; out = {'0': (0, [[F(1)]]), '1': (1, [[F(int(i == j)) for j in range(3)] for i in range(3)])}
    idx2 = list(itertools.product(range(3), repeat=2)); idx3 = list(itertools.product(range(3), repeat=3)); dl = lambda a, b: int(a == b)
    out['S2'] = (2, [[F(dl(i, k)*dl(j, l)+dl(i, l)*dl(j, k), 2)-F(dl(i, j)*dl(k, l), 3) for k, l in idx2] for i, j in idx2])
    out['A2'] = (2, [[F(dl(i, k)*dl(j, l)-dl(i, l)*dl(j, k), 2) for k, l in idx2] for i, j in idx2])
    eps = lambda i, j, k: (i-j)*(j-k)*(k-i)//2
    # A3: projection on eps
    out['A3'] = (3, [[F(eps(*I)*eps(*K), 6) for K in idx3] for I in idx3])
    # S3: symmetric traceless = projection onto span{ x_ijk symmetric, trace 0 }: computed by exact Gram-Schmidt
    def proj(vecs):
        basis = []
        for v in vecs:
            v = [F(x) for x in v]
            for b, nb in basis:
                c = sum(x*y for x, y in zip(v, b))/nb
                if c: v = [x-c*y for x, y in zip(v, b)]
            nv = sum(x*x for x in v)
            if nv: basis.append((v, nv))
        return len(basis), [[sum(b[i]*b[j]/nb for b, nb in basis if b[i] and b[j]) for j in range(len(vecs[0]))] for i in range(len(vecs[0]))]
    sym = []
    for t in itertools.combinations_with_replacement(range(3), 3):
        s = set(itertools.permutations(t)); sym.append([int(I in s) for I in idx3])
    # subtract trace part: symmetric tensors  sym(delta_ij v_k)
    tracepart = [[dl(i, j)*dl(k, v)+dl(i, k)*dl(j, v)+dl(j, k)*dl(i, v) for i, j, k in idx3] for v in range(3)]
    dsym, Ps = proj(sym); dtr, Pt = proj(tracepart); assert (dsym, dtr) == (10, 3)
    out['S3'] = (3, [[Ps[i][j]-Pt[i][j] for j in range(27)] for i in range(27)])
    bs = []
    for a, b in ((0, 1), (0, 2), (1, 2)): bs.append({(a, b): 1, (b, a): 1})
    bs += [{(0, 0): 1, (1, 1): -1}, {(1, 1): 1, (2, 2): -1}]
    dm, Pm = proj([[sum(eps(l, j, k)*b.get((i, l), 0) for l in range(3)) for i, j, k in idx3] for b in bs]); assert dm == 5
    out['M3'] = (3, Pm)
    return out

if __name__ == '__main__':
    # normalisation of the kernels used in verify2.py relative to the true projections
    import importlib.util
    spec = importlib.util.spec_from_file_location('v2', sys.argv[1]); v2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(v2)
    mine = kernels(); scale = {}
    for name, (n, terms) in v2.KER.items():
        idx = list(itertools.product(range(3), repeat=n)); M = [[sum((c for c, pairs in terms if all((i+j)[a] == (i+j)[b] for a, b in pairs)), Fr(0)) for j in idx] for i in idx]
        mm_ = mine[name][1]; c = next(M[i][i]/mm_[i][i] for i in range(len(idx)) if mm_[i][i]); assert all(M[i][j] == c*mm_[i][j] for i in range(len(idx)) for j in range(len(idx))); scale[name] = c
    print('verify2 kernel = c * (projection built here from its range), c =', {k: str(v) for k, v in scale.items()})
    _k = kernels
    def kernels(): return {k: (n, [[scale[k]*x for x in row] for row in M]) for k, (n, M) in _k().items()}
    for fn in sys.argv[2:]:
        for d, p, seed in ((8, 536870909, 1), (12, 536870879, 2), (16, 536870909, 3), (18, 536870879, 4)):
            print(fn.split('/')[-1], 'd =', d, 'p =', p, ' lhs, squares, identities, difference:', run(fn, d, p, seed), flush=True)
