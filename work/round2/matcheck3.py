"""Independent check of identity (5.1) of proof3.tex on random matrices modulo primes, for certificates of any degree.
No word expansion and no canonical forms.  Only the normalisation of the tensor kernels is compared with verify3.py.
Model: P_1,P_2,P_3 commuting antisymmetric d x d matrices mod p, u a random symmetric matrix.  Traces of cyclic words then have exactly the symmetries used in the paper
(rotation, reflection, [P_i,P_j] = 0), so (5.1) must hold for the traces.   python -B matcheck3.py verify3.py INEQ.json ..."""
import json, sys, itertools, importlib.util
from fractions import Fraction as Fr
import numpy as np
from matcheck import mm, mod, kernels

def bm(A, B, p):                                                  # batched product mod p
    hi, lo = A >> 15, A & 32767; return (((hi @ B) % p)*32768+(lo @ B) % p) % p
def run(fn, d, p, seed, KER):
    rng = np.random.default_rng(seed); J = json.load(open(fn)); pol = [mod(c, p) for c in J['p']]; n = len(pol); Id = np.eye(d, dtype=np.int64); inv = lambda k: pow(k, -1, p)
    xi = rng.integers(0, p, size=(3, d//2)); P = np.zeros((3, d, d), dtype=np.int64)
    for j in range(3):
        for k in range(d//2): P[j, 2*k, 2*k+1] = (-xi[j, k]) % p; P[j, 2*k+1, 2*k] = xi[j, k]
    S = rng.integers(0, p, size=(d, d)); u = (S+S.T) % p; mul = lambda A, B: bm(A, B, p); tr = lambda A: int(np.trace(A) % p); Q = sum(mul(P[j], P[j]) for j in range(3)) % p
    # left side: Theta is the derivation P -> -P/2, u -> -u Q u.  Its flow as a power series in s
    fac = [1]
    for k in range(1, n+1): fac.append(fac[-1]*k % p)
    es = lambda a: [pow(a % p, k, p)*inv(fac[k]) % p for k in range(n)]               # exp(a s)
    smul = lambda A, B: [sum(mul(A[i], B[k-i]) for i in range(k+1)) % p for k in range(n)]
    Qs = [Q*c % p for c in es(-1)]; us = [u]
    for k in range(n-1): us.append((-sum(mul(mul(us[a], Qs[b]), us[k-a-b]) for a in range(k+1) for b in range(k+1-a))*inv(k+1)) % p)
    rs = [0]*n
    for j in range(3):
        Pj = [P[j]*c % p for c in es(-inv(2))]; A = smul(Pj, us); B = smul(smul(Pj, Pj), smul(us, us)); AA = smul(A, A)
        for k in range(n): rs[k] = (rs[k]+tr(AA[k])-tr(B[k])) % p
    lhs = sum(pol[k]*fac[k] % p*rs[k] for k in range(n)) % p
    # squares
    def monomial(t, free, pairs, I):
        nl = [e for e in pairs if e[0] != e[1]]; lo = [e[0] for e in pairs if e[0] == e[1]]; out = np.zeros((d, d), dtype=np.int64)
        for K in itertools.product(range(3), repeat=len(nl)):
            gaps = [[] for _ in range(t+1)]
            for g, i in zip(free, I): gaps[g].append(i)
            for (g, h), k in zip(nl, K): gaps[g].append(k); gaps[h].append(k)
            M = Id
            for g in range(t+1):
                for i in gaps[g]: M = mul(M, P[i])
                for _ in range(lo.count(g)): M = mul(M, Q)
                if g < t: M = mul(M, u)
            out = (out+M) % p
        return out
    mid = (u-mul(u, u)+mul(mul(u, Q), u)) % p; sq = 0; cache = {}
    for B in J['blocks']:
        nf, K = KER[B['type']]; idx = list(itertools.product(range(3), repeat=nf)); mons = B['monomials']; key = json.dumps([B['type'], mons])
        if key not in cache: cache[key] = np.array([[monomial(t, f, e, I) for I in idx] for t, f, e in mons])
        X = cache[key]; N, nI = len(mons), len(idx); KK = np.array([[mod(K[i][j], p) for j in range(nI)] for i in range(nI)], dtype=np.int64)
        L = bm(KK, X.transpose(1, 0, 2, 3).reshape(nI, -1), p).reshape(nI, N, d, d).transpose(1, 0, 2, 3)
        if B['form'] == 'V': L = bm(L, mid, p)
        elif B['r']: L = bm(L, u, p)
        if B['l']: L = bm(np.broadcast_to(u, L.shape), L, p)
        G = mm(L.reshape(N, -1), X.reshape(N, -1).T, p); n0 = len(B['rows']); C = np.zeros((n0, N), dtype=np.int64)
        for k, row in enumerate(B['rows']):
            for i, x in row.items(): C[k, int(i)] = mod(x, p)
        Z = np.zeros((n0, n0), dtype=np.int64)
        for i in range(n0):
            for j in range(i+1): Z[i, j] = Z[j, i] = mod(B['Z'][i][j], p)
        sq = (sq+int(((mm(mm(C.T, Z, p), C, p)*G) % p).sum() % p)) % p
    # identities: derivations applied factor by factor; a pair inside one gap is the factor Q
    def der(m, E, extra, dP, dQ, du):
        nl = [e for e in E if e[0] != e[1]]; lo = [e[0] for e in E if e[0] == e[1]]; tot = 0
        for K in itertools.product(range(3), repeat=len(nl)):
            gaps = [[] for _ in range(m)]
            if extra is not None: gaps[0].append(extra)
            for (g, h), k in zip(nl, K): gaps[g].append(k); gaps[h].append(k)
            M0, M1 = Id, np.zeros((d, d), dtype=np.int64)
            for g in range(m):
                for f0, f1 in [(P[i], dP[i]) for i in gaps[g]]+[(Q, dQ)]*lo.count(g)+[(u, du)]: M0, M1 = mul(M0, f0), (mul(M1, f0)+mul(M0, f1)) % p
            tot = (tot+tr(M1)) % p
        return tot
    Z0 = np.zeros((d, d), dtype=np.int64); gd = [([(-Id) % p if i == j else Z0 for i in range(3)], (-2*P[j]) % p, (-2*mul(mul(u, P[j]), u)) % p) for j in range(3)]       # [sqrt(E) x_j, .]
    G_ = lambda m, E: sum(der(m, E, j, *gd[j]) for j in range(3)) % p; h = inv(2); ed = ([(-P[i]*h) % p for i in range(3)], (-Q) % p, (u-mul(u, u)) % p); idt = 0; mem = {}
    def once(t, m, E):
        k = (t, m, json.dumps(E))
        if k not in mem: mem[k] = G_(m, E) if t == 'G' else der(m, E, None, *ed)
        return mem[k]
    for t, m, E, E0, c in J['identities']:
        if t == 'G': assert m >= len(E)+2 if E0 is None else m == len(E)+1 == len(E0)+1
        else: assert t == 'E' and E0 is not None and m >= len(E)+1 and len(E) == len(E0)
        idt = (idt+mod(c, p)*((once(t, m, E)-(0 if E0 is None else once(t, m, E0))) % p)) % p
    return lhs, sq, idt, (lhs-sq-idt) % p
if __name__ == '__main__':
    spec = importlib.util.spec_from_file_location('v3', sys.argv[1]); v3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(v3); mine = kernels(); KER = {}
    for name, (n, terms) in v3.KER.items():
        idx = list(itertools.product(range(3), repeat=n)); M = [[sum((c for c, pairs in terms if all((i+j)[a] == (i+j)[b] for a, b in pairs)), Fr(0)) for j in idx] for i in idx]
        T = mine[name][1]; c = next(M[i][i]/T[i][i] for i in range(len(idx)) if T[i][i]); assert c > 0 and all(M[i][j] == c*T[i][j] for i in range(len(idx)) for j in range(len(idx))); KER[name] = (n, [[c*x for x in r] for r in T])
    for fn in sys.argv[2:]:
        for d, p, seed in ((8, 536870909, 1), (12, 536870879, 2)): print(fn.split('/')[-1], 'd =', d, 'p =', p, ' left side, squares, identities, difference:', run(fn, d, p, seed, KER), flush=True)
