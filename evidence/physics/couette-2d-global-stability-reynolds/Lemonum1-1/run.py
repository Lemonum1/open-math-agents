"""Global stability of 2D plane Couette flow for all 0 < Re <= 527, streamwise period L = 1659/1000.

Certifies 0 <= kappa(1659/1000) <= 1/527 in exact rational, integer and outward-rounded ball arithmetic.
Prints {"interval": ["0", "1/527"]} on its last line. Method and error analysis: README.md.

Provenance and licence. The verifier core below is the program of PR #304796 (treybeathard, certifying 1/526),
which builds on PR #297779 (rongou), PR #287355 (CharlyCst), jaykobdetar and moussan; it is used under the
Apache License 2.0 of the repository. Changes made in this file (Lemonum1-1, with Claude Code / claude-opus-5-5):
  * the 526 driver verify_all is replaced by verify_all_x (same order of checks; stage specification below);
    a stage may be certified at its own integer Reynolds number R_j >= R (its inequality then holds on (0, R_j]);
  * StageX: the 526 Stage with an optional third moment profile (harmonic k = 3; unused by this certificate);
  * certify_nodes_x: the 526 node certificate for D = 1, 3 or 5 moment coordinates, with the boundary tail
    charges of each moment harmonic, and an a priori (Higham Thm 10.3) Cholesky positive-definiteness bound
    whose margin is the smallest of 2^-22, ..., 2^-16 for which every check of the node passes;
  * check_cover_tree: the moment domain is covered by the leaves of an explicit split tree, each leaf checked by
    a rigorous floating Bernstein bound (rigorous_bernstein: BoxChecker);
  * certificate data (PAYLOAD): stages 1-2 are new (R_j = 533); stages 3-5 keep the PR #304796 mean shifts, test
    profiles, rates and identity terms with new radii and caps (R_j = 528, 528, 527); the last stage keeps the PR
    #304796 test profiles, rate and identity terms with a re-optimised mean shift and new caps; every node
    multiplier, node choice and cover tree is new; the basin keeps the PR #304796 modes with new cells and
    identity vectors.
The 526 core functions (Forms, Stage algebra, reduce_form, direct_entry, build_H_in, verify_basin, pd, ...) are
unchanged.
"""

# ====================================================================================================
# Core verifier of PR #304796 (treybeathard; Apache-2.0), unchanged except that its 526 driver
# (verify_all) is left out.
# ====================================================================================================
"""Adaptive-Tier & Grouped-Identity Ball-Arithmetic Verifier Core for 2D Plane Couette Global Stability.

Incorporates all Strike-1 Astra 6.3 pre-mortem requirements:
  - F5: Explicit physical indexing documentation; H_in rebuilt cleanly from exact profile data per tier.
  - F6: Separated vertex certification & stage-wide cover verification (global duplicate rejection,
        merged integer Y_int dict across tiers, single check_moment_cover call per stage).
  - F7: Sequential per-tier streaming inside each stage (retains only compact predecessor row +
        integer Y_int bounds, keeping peak RSS around ~400 MiB, well within the 2 GiB Docker limit).
  - Signed horizontal/vertical predecessor mass tail deduction (Astra Strike-1 Harvest):
        c0_h = (s_v - rho + R * bound[0]) / 2  on omitted horizontal modes |k| > K,
        c0_v = (|s_v - rho| + R * bound[0]) / 2 on vertical modes n > N.
  - Grouped equivariant stress identities `thetas[g]` in verify_basin (5 harmonic buckets preserved).
"""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import base64
import itertools
import json
import lzma
import sys
import time
from fractions import Fraction as F
from math import isqrt

import numpy as np


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise ArithmeticError(msg)


def mag(x):
    return np.abs(x.real) + np.abs(x.imag) if np.iscomplexobj(x) else np.abs(x)


EPS = 2.0**-47
PAD = 1.0e-220
ID_SCALE = 2**30
Y_SCALE = 2**28
PHASE = 15000

# Adaptive truncation tiers (N, K, d=17): dim in {511, 647, 883} <= 1024.
# Every fixed profile / moment / outer Fij row has |k| <= 4 and physical vertical index <= 19 < 35.
TIERS = (
    (35, 7, 17),   # Tier 0: dim=511, h_cap=918.0
    (39, 8, 17),   # Tier 1: dim=647, h_cap=1161.9
    (43, 10, 17),  # Tier 2: dim=883, h_cap=1735.6
)


class B:
    """Complex disks in the l1 norm on real and imaginary parts."""

    __array_priority__ = 10000

    def __init__(self, c, r=0.0):
        self.c = np.asarray(c, dtype=complex if np.iscomplexobj(c) else float)
        self.r = np.broadcast_to(np.asarray(r, dtype=float), self.c.shape)

    def __getitem__(self, key):
        return B(self.c[key], self.r[key])

    def __neg__(self):
        return B(-self.c, self.r)

    @property
    def H(self):
        return B(self.c.conj().T, self.r.T)

    @property
    def conj(self):
        return B(self.c.conj(), self.r)

    @property
    def re(self):
        return B(self.c.real, self.r)

    @property
    def im(self):
        return B(self.c.imag, self.r)

    def __add__(self, Y):
        y = ball(Y)
        c = self.c + y.c
        r = (self.r + y.r + EPS * mag(c)) * (1 + EPS) + PAD
        return B(c, r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-ball(y))

    def __rsub__(self, y):
        return ball(y) + (-self)

    def __mul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        r = (a * (y.r + EPS * b) + self.r * (b + y.r)) * (1 + 4 * EPS) + PAD
        return B(self.c * y.c, r)

    __rmul__ = __mul__

    def __matmul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        q = EPS * (self.c.shape[-1] + 1)
        r = (a @ (y.r + q * b) + self.r @ (b + y.r)) * (1 + 4 * q) + PAD
        return B(self.c @ y.c, r)

    def reciprocal(self):
        x = self.c
        check(x.ndim == 0 and not np.iscomplexobj(x) and x > self.r, "reciprocal not positive")
        d = 1.0 / x
        return B(d, (d * self.r / (x - self.r) + EPS * d) * (1 + 4 * EPS) + PAD)

    def upper(self):
        return float(np.nextafter(self.c + self.r, np.inf))

    def lower(self):
        return float(np.nextafter(self.c - self.r, -np.inf))

    def abs_upper_ball(self):
        """Outward nonnegative scalar ball bounding |x| for all real x in self."""
        check(self.c.ndim == 0 and not np.iscomplexobj(self.c), "abs_upper_ball scalar real")
        u = float(np.nextafter(abs(float(self.c)) + float(self.r), np.inf))
        return B(u, 0.0)

    def sym(self):
        return (self + self.H) * 0.5


def ball(x):
    return x if isinstance(x, B) else B(x)


def vec(x, scale_exp=35):
    a = np.asarray(x, dtype=object)
    check(all(type(v) is int and abs(v) < 2**53 for v in a.flat), "vec int range")
    return B(np.asarray(x, dtype=float) * (2.0**-scale_exp))


def scalar(x, scale_exp=35):
    return vec([x], scale_exp=scale_exp)[0]


def rational(x):
    u = float(x)
    check(np.isfinite(u) and (x == 0 or abs(u) > 1.0e-140), "rational range")
    return B(u, abs(u) * EPS + PAD)


def exactroot(x):
    q = 1 << 52
    a = isqrt(x.numerator * q * q // x.denominator)
    check(0 <= a < 2**53)
    return B(a / q, 2.0**-52)


def atan_rat(q):
    return sum(F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(19))


def wave():
    w = (16 * atan_rat(5) - 4 * atan_rat(239)) * F(2000, 1659)
    return B(float(w), 2.0**-48)


def outer(a, b):
    a = ball(a)
    b = ball(b)
    return a[:, None] * b[None, :]


def zero(n):
    return B(np.zeros((n, n)))


def blank(n):
    t = zero(n)
    t.r = t.r.copy()
    return t


def hcat(a, b):
    return B(np.hstack((a.c, b.c)), np.hstack((a.r, b.r)))


def patch(A, rows, cols, T):
    key = np.ix_(rows, cols)
    v = A[key] + T
    A.c[key] = v.c
    A.r[key] = v.r


def sparse(dim, indices, value):
    ve = np.zeros(dim)
    ve[indices] = value.c
    check(np.all(value.r == 0))
    return B(ve)


def scatter(t, a, i):
    x = B(np.zeros(a))
    x.r = x.r.copy()
    x.c[i] = t.c
    x.r[i] = t.r
    return x


def asrat(matrix):
    c = np.array(matrix, dtype=float)
    return B(c, EPS * np.abs(c) + PAD)


def gaunt(d, n):
    out = np.zeros((n * n, d))
    for i in range(n):
        v = [F(int(i == j), 2 * i + 1) for j in range(n + d)]
        last = [F(0)] * len(v)
        for k in range(d):
            out[i * n : i * n + n, k] = list(map(float, v[:n]))
            if k == d - 1:
                break
            t = []
            for j in range(len(v) - 1):
                z = ((j + 1) * v[j + 1] + j * v[j - 1]) / (2 * j + 1)
                t.append(((2 * k + 1) * z - k * last[j]) / (k + 1))
            last, v = v, t
    return B(out, EPS * np.abs(out) + PAD)


def bernstein_poly(d):
    M = []

    def raise1(row, a=F(1), b=F(1)):
        n = len(row)
        return [
            ((n - k) * a * x + k * b * y) / n for k, (x, y) in enumerate(zip(row + [F(0)], [F(0)] + row))
        ]

    for i in range(32):
        a = F(i - 16, 16)
        b = a + F(1, 16)
        p = [[F(1)], [a, b]]
        for k in range(1, d - 1):
            t = raise1(p[-1], a, b)
            u = raise1(raise1(p[-2]))
            p.append([((2 * k + 1) * x - k * y) / (k + 1) for x, y in zip(t, u)])
        for r in range(d):
            while len(p[r]) < d:
                p[r] = raise1(p[r])
        M.extend(zip(*p))
    return asrat(M)


class Forms:
    """Exact-polynomial Fourier--Legendre operators with outward ball bounds."""

    def __init__(self, N=41, K=9, d=17):
        self.N = N
        self.K = K
        self.d = d
        self.tail_shift = d + 2
        self.alpha = wave()
        self.n = N + 3
        self.dim = N + 2 * K * (N - 1)
        n = self.n
        J = np.arange(n)
        u = np.sqrt(2 * J + 1.0)
        self.root = B(u, u * EPS)
        P = np.zeros((n, n))
        for i in range(1, n - 1):
            x = F(1, 2 * (2 * i + 1))
            P[i + 1, i] = float(x)
            P[i - 1, i] = -float(x)
        self.P = B(P, np.abs(P) * EPS + PAD)
        self.inj = B(np.eye(n)) * self.root[None, :]
        self.I = self.P @ self.inj
        self.II = self.P @ self.I
        self.gaunt = gaunt(d, n)
        self.bern = bernstein_poly(d)
        self.measure = B(1 / (2 * J + 1.0), EPS / (2 * J + 1.0))
        self.mass = B(np.diag(self.measure.c), np.diag(self.measure.r))
        self.coord = self.mult(B(np.eye(d)[:, 1] * 0.5))

        self.ids = {0: np.arange(N)}
        self.fields = {0: (self.I[:, 1 : N + 1], B(np.zeros((n, N))))}
        self.l = [B(np.zeros((N, N)))]
        self.g = [self.gram(self.fields[0][0])]
        self.diff = [B(np.eye(N))]
        self.proj = [B(np.eye(N))]
        self.zeta = B(np.array([1j**i for i in range(N - 1)])) * exactroot(F(1, 2))
        for k in range(1, K + 1):
            a = self.alpha * k
            ids = N + np.arange((2 * k - 2) * (N - 1), 2 * k * (N - 1))
            self.ids[k] = self.ids[-k] = ids
            X = self.extend(self.I)
            Y = self.extend(self.II) * (-1j) * a
            self.fields[k] = (X, Y)
            self.fields[-k] = (X.conj, Y.conj)
            xg = self.gram(X) * 2
            yg = self.gram(Y) * 2
            self.g.append(xg + yg)
            L = (X.H @ (self.coord @ X) + Y.H @ (self.coord @ Y)) * (1j) * a + X.H @ (self.mass @ Y)
            self.l.append(2 * L.re)
            E = B(np.eye(len(ids)))
            self.diff.append(E + a * a * (2 * xg + yg))
            self.proj.append(E + a * a * (4 * self.gram(X, N) + 2 * self.gram(Y, N - 1)))

    def extend(self, H):
        u = H[:, 2 : self.N + 1] * self.zeta[None, :]
        return hcat(u, 1j * u)

    def mult(self, c):
        a = self.gaunt @ c[: self.d]
        return B(a.c.reshape(self.n, self.n), a.r.reshape(self.n, self.n))

    def gram(self, X, j=None):
        Y = X[:j, :]
        return (Y.H @ (Y * self.measure[:j, None])).re

    def coeffs(self, k, c):
        t = c * self.zeta[: len(c.c)]
        a = self.alpha * k
        ids = np.arange(2, 2 + len(c.c))
        H = self.inj[:, ids] @ t
        X = self.I[:, ids] @ t
        Y = self.II[:, ids] @ t
        return 1j * a * X, 0.5 * (H + a * a * Y)

    def mono(self, x):
        check(np.max(mag(x.c[self.d :]), initial=0.0) == 0.0, "polynomial degree exceeds H.d")
        return self.bern @ x[: self.d]

    def sup(self, x):
        y = self.mono(x)
        return B(float(np.max(np.sqrt(y.c.real**2 + y.c.imag**2) + y.r)) * (1 + 1.0e-10) + 1.0e-12)

    def stress(self, k, c):
        f, g = self.coeffs(k, c)
        bound = max(self.sup(f + 1j * g).c, self.sup(f - 1j * g).c)
        u = self.mult(f)
        v = self.mult(g)
        Re = blank(self.dim + 1)
        Im = blank(self.dim + 1)
        for i in range(-self.K, self.K - k + 1):
            j = i + k
            x, y = self.fields[i]
            X, Y = self.fields[j]
            h = X.H @ (u @ x + v @ y) + Y.H @ (v @ x - u @ y)
            patch(Re, self.ids[j], self.ids[i], 2 * h.re)
            patch(Im, self.ids[j], self.ids[i], -2 * h.im)
        return Re.sym(), Im.sym(), B(bound)

    def stress_k0(self, v0_full):
        Vp = self.inj[:, 1 : self.N + 1] @ v0_full
        bound = self.sup(Vp) * 0.5
        T = self.mult(Vp)
        S0 = blank(self.dim)
        for k in range(1, self.K + 1):
            X, Y = self.fields[k]
            blk = (2 * (X.H @ (T @ Y)).re).sym()
            patch(S0, self.ids[k], self.ids[k], blk)
        return S0.sym(), bound


def loss(H, j):
    return (1 + (H.alpha * H.alpha) * (H.K**2) * rational(F(1, (2 * j - 3) * (2 * j + 1)))) * rational(
        F(1, (2 * j - 1) * (2 * j + 3))
    )


def pd_factor_rowsum(X, r_rowsum, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    check(np.all(np.isfinite(r_rowsum)) and np.all(r_rowsum >= 0))
    r_rowsum = r_rowsum * (1.0 + 1.0e-9) + 1.0e-100
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        res = X - L @ L.T
        res.flat[:: n + 1] -= margin
        ares = np.abs(res)
        err = float(np.max(r_rowsum + np.sum(np.maximum(ares, ares.T), axis=1)))
        err += (4 * EPS * n) * float(np.sum(L**2)) + EPS * float(np.max(np.sum(np.abs(X), axis=1)))
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


def pd_factor(A, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    X = A.c
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    r_sym = np.maximum(A.r, A.r.T)
    return pd_factor_rowsum(X, np.sum(r_sym, axis=1), margins=margins)


def pd(A):
    _, gamma = pd_factor(A)
    return gamma


def component(H, p, im):
    n = H.N
    if p == 0:
        return H.ids[0]
    return H.ids[p][(n - 1) * im : (n - 1) * (im + 1)]


def build_H_in(H, modes):
    """Build exact representation of the inner quadratic form I = ||u||^2 + sum eta_a |a_a|^2 on Forms H."""
    H_in = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
    for md in modes:
        p = int(md["k"])
        eta = F(md["eta"])
        check(-1 < eta < 0 and 0 <= p <= min(H.K, 3), "H_in mode spec")
        ix = H.ids[p]
        G = H.g[p]
        co = vec(md["coeff"])
        if p == 0:
            check(len(co.c) <= (H.d - 1) // 2, "H_in k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
        else:
            check(len(co.c) <= H.d - 4, "H_in kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
    return H_in


class Stage:
    """Outer absorbing stage at Reynolds number R (with r=0 form E and r=R pencil A)."""

    def __init__(self, H, R_val, prev, row):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2
        max_uv = H.d - 4
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 30 and H.K >= 6, "Stage deg")
        check(b > 2**14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1 : N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2):
                i = 2 * k - 1
                co = vec(u if k == 1 else v)
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k == 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v[i + ii]
                        cross = h @ ap
                        e = a @ h + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0**-23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = (
            self.S + outer(z, scatter(gw, d + 1, H.ids[0])).sym() + outer(z, z) * (0.5 * (ww - b * b))
        )
        self.target = self.S + outer(z, z) * (0.5 * (b * b - goal * goal))
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= min(len(ix), 10) and abs(k_code) <= 4)
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def direct_entry(stage, H_in, radius):
    d = stage.H.dim
    target = blank(d + 1)
    block = H_in * 0.5
    target.c[:d, :d], target.r[:d, :d] = block.c, block.r
    value = rational(-radius * radius / 2)
    target.c[d, d], target.r[d, d] = value.c, value.r
    change = (stage.target - target) * stage.s
    stage.E = stage.E + change
    stage.A[5] = stage.A[5] + change
    stage.target = target


def reduce_form(Q, M, r, rho, c1, c2):
    """Exact horizontal and vertical tail deduction (with exact signed predecessor mass term)."""
    H = Q.H
    n = H.N
    k = H.K
    diff_sr = Q.s - rho
    c0_h = (diff_sr + r * Q.bound[0]) * 0.5 + Q.delta
    c0_v = (diff_sr.abs_upper_ball() + r * Q.bound[0]) * 0.5 + Q.delta
    c = c1 + c2
    check((H.alpha * H.alpha * (k + 1) ** 2 - c0_h - 2 * c).lower() > 0, "horiz tail")
    a = M.sym()
    a.r = a.r.copy()
    for i, t in [(k, c), (k - 1, c2)]:
        patch(a, H.ids[i], H.ids[i], -t * H.g[i])
    C = c0_v + 3 * c
    j = n + 1 - H.tail_shift
    tail = loss(H, n + 1)
    p = C * C * tail * loss(H, j) * (1 - C * tail).reciprocal()
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k)] >= j)[0]
    minus = a[shell, shell] - p
    a.c[shell, shell] = minus.c
    a.r[shell, shell] = minus.r
    g = np.ones(H.dim + 1)
    g[-1] = 5.0
    return a * B(g[:, None] * g[None, :])


CORNERS = tuple(itertools.product((0, 1), repeat=3))
CUBIC_GRID = tuple(itertools.product(range(4), repeat=3))
TO_BERNSTEIN = np.array([[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], dtype=object)
WEIGHTS = [
    [(i if a else 3 - i) * (j if b else 3 - j) * (k if c else 3 - k) for i, j, k in CUBIC_GRID]
    for a, b, c in CORNERS
]


def check_moment_cover(lower_bounds):
    def visit(lo, hi, depth):
        div = 2**depth
        if sum(max(0, l, -h) ** 2 for l, h in zip(lo, hi)) > div**2:
            return 1
        corners = [tuple(F(h if b else l, div) for b, l, h in zip(bits, lo, hi)) for bits in CORNERS]
        if all(v in lower_bounds for v in corners):
            sites = np.array(
                [
                    [3 * l + i * (h - l) for l, h, i in zip(lo, hi, ijk)] + [3 * div]
                    for ijk in CUBIC_GRID
                ],
                dtype=object,
            )
            samples = np.zeros(64, dtype=object)
            for v, weights in zip(corners, WEIGHTS):
                values = np.sum((sites @ lower_bounds[v]) * sites, axis=1)
                samples += np.array(weights, dtype=object) * values
            check(all(type(v) is int for v in samples))
            coefficients = samples.reshape(4, 4, 4)
            for axis in range(3):
                coefficients = np.moveaxis(
                    np.tensordot(TO_BERNSTEIN, coefficients, axes=(1, axis)), 0, axis
                )
            if min(coefficients.flat) > 0:
                return 1
        check(depth < 12, "bernstein depth exceeded")
        mid = [l + h for l, h in zip(lo, hi)]
        return sum(
            visit(
                [m if b else 2 * l for b, m, l in zip(bits, mid, lo)],
                [2 * h if b else m for b, m, h in zip(bits, mid, hi)],
                depth + 1,
            )
            for bits in CORNERS
        )

    return visit([0, -1, 0], [1, 1, 1], 0)


def solve_lower_blocked(L, RHS, bs=64):
    n = L.shape[0]
    Z = RHS.copy()
    for i in range(0, n, bs):
        i2 = min(n, i + bs)
        Z[i:i2] = np.linalg.solve(L[i:i2, i:i2], Z[i:i2])
        if i2 < n:
            Z[i2:] -= L[i2:, i:i2] @ Z[i:i2]
    return Z


def certify_nodes_on_tier(stage, prev, tier_nodes, bounds, mu=200.0):
    """Certify a subset of vertices on a single truncation tier, writing exact integer Y_int into `bounds`.
    Separating vertex certification from check_moment_cover ensures:
      - One global coordinate uniqueness check across all tiers (F6)
      - Sequential tier streaming with bounded memory (F7)
      - Each vertex certifies M_v(z) >= ell(z)^T Y_v ell(z) on the full infinite-dimensional Hilbert space V!
    """
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    T4_rows = [stage.ell[1], stage.ell[3], stage.ell[4], stage.ell[5]]
    T4 = B(np.stack([v.c for v in T4_rows]), np.stack([v.r for v in T4_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    T4 = T4 * B(scale)
    T4H = T4.H
    mu_I4 = B(mu * np.eye(4))
    mu_TtT = (T4H @ T4) * B(mu)

    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    A1_s = (stage.A[1].sym() * g2).sym()
    A3_s = (stage.A[3].sym() * g2).sym()
    A4_s = (stage.A[4].sym() * g2).sym()
    Sp_s = (prev.S.sym() * g2).sym()
    G_s = (stage.target.sym() * g2).sym()

    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    A1_c, A1_rs, A1_as, A1_ars = rowsums(A1_s)
    A3_c, A3_rs, A3_as, A3_ars = rowsums(A3_s)
    A4_c, A4_rs, A4_as, A4_ars = rowsums(A4_s)
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)
    G_c, G_rs, G_as, G_ars = rowsums(G_s)

    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh)[0]
    ix_K = H.ids[k_max]
    ix_Km1 = H.ids[k_max - 1]
    gK_c, gK_rs, gK_as, gK_ars = rowsums(H.g[k_max].sym())
    gKm1_c, gKm1_rs, gKm1_as, gKm1_ars = rowsums(H.g[k_max - 1].sym())
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    R_bnd0 = B(stage.R) * stage.bound[0]
    R_m1_b1 = stage.R * stage.m[1] * stage.bound[1]
    R_m2_b2 = stage.R * stage.m[2] * stage.bound[2]

    eps_cs = 2.0**-32
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    for pt_str, rho_str, shift_str in tier_nodes:
        t = tuple(F(s) for s in pt_str)
        rho = F(rho_str)
        sh_f = F(shift_str)
        check(len(t) == 3 and t[0] >= 0 and rho >= 0 and sh_f <= 0 and t not in bounds, "node spec")
        x, y, w = map(rational, t)
        r_b = rational(rho)
        extra = -rational(sh_f)
        s_v = stage.s - extra
        check(s_v.lower() > 0, "positive rate")

        # Exact signed horizontal & vertical tail deductions (Astra Strike-1 Harvest)
        diff_sr = s_v - r_b
        c0_h = (diff_sr + R_bnd0) * 0.5 + stage.delta
        c0_v = (diff_sr.abs_upper_ball() + R_bnd0) * 0.5 + stage.delta
        c1 = R_m1_b1 * x
        c2 = R_m2_b2 * exactroot(t[1] ** 2 + t[2] ** 2)
        c_tot = c1 + c2
        check((h_cap - c0_h - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0_v + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        xc, yc, wc, rc = float(x.c), float(y.c), float(w.c), float(r_b.c)
        ax, ay, aw, ar = abs(xc), abs(yc), abs(wc), abs(rc)
        np.copyto(K_c, A5_c)
        if xc != 0.0:
            K_c += xc * A1_c
        if yc != 0.0:
            K_c += yc * A3_c
        if wc != 0.0:
            K_c += wc * A4_c
        if rc != 0.0:
            K_c += rc * Sp_c
        ec = float(extra.c)
        if ec != 0.0:
            K_c += ec * G_c
        K_rs = (
            A5_rs
            + ax * A1_rs
            + float(x.r) * A1_ars
            + ay * A3_rs
            + float(y.r) * A3_ars
            + aw * A4_rs
            + float(w.r) * A4_ars
            + ar * Sp_rs
            + float(r_b.r) * Sp_ars
            + abs(ec) * G_rs
            + float(extra.r) * G_ars
            + (12.0 * EPS) * (A5_as + ax * A1_as + ay * A3_as + aw * A4_as + ar * Sp_as + abs(ec) * G_as)
        ) * (1.0 + 16.0 * EPS) + pad_row

        ct_c, ct_r = float(c_tot.c), float(c_tot.r)
        c2_c, c2_r = float(c2.c), float(c2.r)
        K_c[np.ix_(ix_K, ix_K)] -= ct_c * gK_c
        K_rs[ix_K] += (ct_c * gK_rs + ct_r * gK_ars + (3.0 * EPS) * ct_c * gK_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_K]), axis=1)
        K_c[np.ix_(ix_Km1, ix_Km1)] -= c2_c * gKm1_c
        K_rs[ix_Km1] += (c2_c * gKm1_rs + c2_r * gKm1_ars + (3.0 * EPS) * c2_c * gKm1_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_Km1]), axis=1)

        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        L, gamma = pd_factor_rowsum(K_c, K_rs, margins=(2.0**-16, 2.0**-18, 2.0**-20, 2.0**-22))
        Z = solve_lower_blocked(L, T4H.c, bs=64)
        E_ball = T4H - B(L) @ B(Z)
        E_abs = np.abs(E_ball.c) + E_ball.r
        e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

        S_ball = B(Z).H @ B(Z)
        S_c = 0.5 * (S_ball.c + S_ball.c.T)
        W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
        Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(4)
        Y_int = np.array([[round(float(val) * Y_SCALE) for val in row] for row in Y_cand], dtype=object)
        for i in range(4):
            for j_i in range(i + 1, 4):
                Y_int[j_i, i] = Y_int[i, j_i]
        check(all(abs(v) < 2**53 for row in Y_int for v in row), "Y_int float64 exactness")

        W_ball = B(np.array(Y_int, dtype=float) * (2.0**-28)) + mu_I4
        pd_factor(W_ball, margins=(2.0**-10, 2.0**-15, 2.0**-20, 2.0**-25))
        pd_factor(
            W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
            margins=(2.0**-24, 2.0**-28, 2.0**-32, 2.0**-36, 2.0**-40),
        )
        W_abs = np.abs(W_ball.c) + W_ball.r
        W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
        check(inv_eps_fac * e_E_sq * W_fro_u < gamma, "Schur residual check failed")

        bounds[t] = Y_int


def close_tails_basin(H, R_val, matrix, harmonic, charge, delta_eff, factors=None):
    if factors is None:
        factors = [F(1)] * 5
    dmin, dh = min(factors), factors[-1]
    c0 = B(R_val * 0.5) + rational(delta_eff)
    global_charge = charge * rational(1 / dmin)
    tail_charge = charge * rational(1 / dh)
    if harmonic == 0:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - tail_charge).lower() > 0, "basin k=0 horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        C = c0 + global_charge
    else:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - 2 * tail_charge).lower() > 0, "basin horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        for k in range(H.K - harmonic + 1, H.K + 1):
            patch(lowered, H.ids[k], H.ids[k], -charge * H.g[k])
        C = c0 + 3 * global_charge
    first = H.N + 1 - H.tail_shift
    tail = loss(H, H.N + 1)
    cost = C * C * tail * loss(H, first) * (1 - C * tail).reciprocal()
    degrees = np.r_[np.arange(1, H.N + 1), np.tile(np.arange(2, H.N + 1), 2 * H.K)]
    shell = np.where(degrees >= first)[0]
    weights = np.concatenate([np.full(len(H.ids[k]), float(factors[min(k, 4)])) for k in range(H.K + 1)])
    diagonals = lowered[shell, shell] - cost * asrat(weights[shell])
    lowered.c[shell, shell] = diagonals.c
    lowered.r[shell, shell] = diagonals.r
    return lowered


def basin_identities_spec(modes, K, N, id_deg):
    m = len(modes)
    check(id_deg == 13 and 2 * id_deg <= N and K >= 6)
    n0 = 2 * id_deg
    nk = min(id_deg, N - 1)
    specs = []
    for a in range(m):
        pa = modes[a]["k"]
        if pa >= 1:
            for j in range(0, n0, 2):
                specs.append([(a, F(1), a, 1, 0, 0, j)])
    for a in range(m):
        pa = modes[a]["k"]
        ea = F(modes[a]["eta"])
        for b in range(a + 1, m):
            pb = modes[b]["k"]
            eb = F(modes[b]["eta"])
            if pa == 0 and pb == 0:
                for j in range(1, n0, 2):
                    specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
            elif pa == 0 and pb >= 1:
                for j in range(nk):
                    specs.append(
                        [
                            (b, F(1) / eb, a, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 1, pb, 1, j),
                        ]
                    )
            else:
                r = pb - pa
                if r == 0:
                    for j in range(1, n0, 2):
                        specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
                    for j in range(0, n0, 2):
                        specs.append([(a, F(1) / ea, b, 1, 0, 0, j), (b, F(1) / eb, a, 1, 0, 0, j)])
                elif r <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, r, 0, j),
                                (a, F(1) / ea, b, 1, r, 1, j),
                                (b, F(-1) / eb, a, 0, r, 0, j),
                                (b, F(1) / eb, a, 1, r, 1, j),
                            ]
                        )
                rs = pa + pb
                if rs <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, rs, 0, j),
                                (a, F(1) / ea, b, 1, rs, 1, j),
                                (b, F(-1) / eb, a, 0, rs, 0, j),
                                (b, F(-1) / eb, a, 1, rs, 1, j),
                            ]
                        )
    return specs


def verify_basin(H, R_val, data):
    """Prove local decay at both endpoints with grouped cell-dependent equivariant stress identities."""
    modes = data["modes"]
    delta = F(data["delta"])
    radius = F(data["radius"])
    id_deg = int(data["id_deg"])
    check(
        radius > 0 and delta > 0 and [md["k"] for md in modes] == [0, 1, 1, 2, 2, 3, 3], "basin header"
    )
    mode_ks = [int(md["k"]) for md in modes]
    check(mode_ks == sorted(mode_ks) and all(0 <= k_m <= min(H.K, 3) for k_m in mode_ks), "mode k")
    m = len(modes)

    H_in = blank(H.dim)
    P_occ = blank(H.dim)
    B_Re = blank(H.dim)
    B_0 = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
        patch(B_Re, ix, ix, H.proj[k] + R_val * H.l[k].sym() - rational(delta) * H.g[k])
        patch(B_0, ix, ix, H.proj[k] - rational(delta) * H.g[k])

    moms = {}
    raw_stress = []
    sups = []
    etas = []
    ws = []
    for a, md in enumerate(modes):
        p = int(md["k"])
        eta = F(md["eta"])
        w_occ = F(md["w_occ"])
        check(-1 < eta < 0 and w_occ > 0, "mode eta/w_occ")
        etas.append(eta)
        ws.append(w_occ)
        ix = H.ids[p]
        G = H.g[p]
        if p == 0:
            co = vec(md["coeff"])
            check(len(co.c) <= (H.d - 1) // 2, "k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            moms[(a, 0)] = (ix, mom)
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
            patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
            t0 = H.diff[0] @ v
            dB = rational(eta) * outer(mom, t0).sym()
            patch(B_Re, ix, ix, dB)
            patch(B_0, ix, ix, dB)
            S0, sup0 = H.stress_k0(v)
            raw_stress.append(S0)
            sups.append(sup0)
        else:
            co = vec(md["coeff"])
            check(len(co.c) <= H.d - 4 and p <= H.K, "kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                moms[(a, ph)] = (ix, mom)
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
                patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
                tRe = H.diff[p] @ v + R_val * (H.l[p].H @ v)
                t0 = H.diff[p] @ v
                patch(B_Re, ix, ix, rational(eta) * outer(mom, tRe).sym())
                patch(B_0, ix, ix, rational(eta) * outer(mom, t0).sym())
            re_m, _, sup_p = H.stress(p, co)
            raw_stress.append(re_m[:-1, :-1])
            sups.append(sup_p)

    for k in range(min(H.K, 3) + 1):
        ix = H.ids[k]
        pd(H_in[np.ix_(ix, ix)] - P_occ[np.ix_(ix, ix)])

    pd(close_tails_basin(H, 0, B_0, 1, B(0.0), delta))
    pd(close_tails_basin(H, R_val, B_Re, 1, B(0.0), delta))

    specs = basin_identities_spec(modes, H.K, H.N, id_deg)
    thetas = data["thetas"]
    check(isinstance(thetas, list) and len(thetas) >= 1, "basin thetas")
    for th in thetas:
        check(len(th) == len(specs) and all(type(v) is int and abs(v) < 2**53 for v in th), "theta len/int")

    # Group cells by theta_idx to stream corrected stress matrices one group at a time (F7 memory hygiene)
    cells_by_g = {}
    low = F(0)
    cell_bounds = []
    for ci, cell in enumerate(data["cells"]):
        high = F(cell["high"])
        check(low < high <= 1, "cell ordering")
        g_idx = int(cell.get("theta_idx", 0))
        check(0 <= g_idx < len(thetas), "theta_idx range")
        cell_bounds.append((ci, low, high, g_idx, cell))
        cells_by_g.setdefault(g_idx, []).append((ci, low, high, cell))
        low = high
    check(low == 1, "occupation cover")

    n_checks = 0
    for g_idx, group_cells in cells_by_g.items():
        corr = [blank(H.dim) for _ in range(m)]
        for coeff_int, terms in zip(thetas[g_idx], specs):
            if coeff_int == 0:
                continue
            for target, sc_rat, mom_a, mom_ph, fk, fph, fj in terms:
                ix_m, mom_v = moms[(mom_a, mom_ph)]
                col_idx = H.ids[fk][fph * (H.N - 1) + fj] if fk >= 1 else H.ids[0][fj]
                val = mom_v * rational(sc_rat * F(coeff_int, ID_SCALE))
                patch(corr[target], ix_m, np.array([col_idx]), B(val.c[:, None], val.r[:, None]))
        stress_g = [(raw_stress[a] + corr[a].sym()).sym() for a in range(m)]
        del corr

        for _ci, lo_c, hi_c, cell in group_cells:
            alphas = [F(x) for x in cell["alpha"]]
            sigmas = [F(x) for x in cell["sigma"]]
            check(len(alphas) == m and len(sigmas) == m, "cell dims")
            check(all(a >= 0 for a in alphas) and all(s > 0 for s in sigmas), "cell signs")
            shares = [[F(d) for d in row] for row in cell["share"]]
            check(len(shares) == m and all(len(v) == 5 and min(v) > 0 for v in shares), "cell shares")
            for j in range(5):
                lhs = (
                    (R_val * radius) ** 2
                    * hi_c
                    * sum((etas[a] * sigmas[a] * shares[a][j]) ** 2 / ws[a] for a in range(m))
                )
                check(lhs < 1, "harmonic budget")
            occupation = rational(lo_c) * H_in - P_occ
            for a in range(m):
                p = mode_ks[a]
                al = alphas[a]
                inv = rational(1 / sigmas[a])
                factors = shares[a]
                base = rational(al) * occupation
                base.r = base.r.copy()
                for k in range(H.K + 1):
                    ix = H.ids[k]
                    patch(base, ix, ix, rational(factors[min(k, 4)]) * B_Re[np.ix_(ix, ix)])
                for sign in (1, -1) if p == 0 else (1,):
                    test = base + sign * inv * stress_g[a]
                    pd(
                        close_tails_basin(
                            H, R_val, test, p, inv * sups[a], delta + al * lo_c / min(factors), factors
                        )
                    )
                    n_checks += 1
        del stress_g
    return n_checks

# ====================================================================================================
# Rigorous floating Bernstein box check (this build).
# ====================================================================================================
U = 2.0 ** -53
TB = np.array([[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], float)
TBA = np.abs(TB)


def gamma(n):
    return n * U / (1.0 - n * U)


class BoxChecker:
    def __init__(self, D):
        self.D = D
        self.corners = list(itertools.product((0, 1), repeat=D))
        self.grid = np.array(list(itertools.product(range(4), repeat=D)), float)        # 4^D x D, entries 0..3
        # integer multilinear weights: corner bit 1 -> i, bit 0 -> 3 - i
        self.W = np.array([np.prod(np.where(np.array(bits)[None, :] == 1, self.grid, 3.0 - self.grid), axis=1)
                           for bits in self.corners])                                   # 2^D x 4^D
        # number of products in the longest sum chain (sample: 2^D corners x (D+1)^2 terms, each product of 4 ints;
        # transform: 4 terms per axis, D axes) -> bound for gamma
        self.n_s = (2 ** D) * (D + 1) ** 2 + 8
        self.n_t = 4 * D + 4

    def check(self, lo, hi, div, Ys):
        """lo, hi: integer endpoints at scale div (t = lo/div ...). Ys: list of 2^D (D+1)x(D+1) float arrays holding
        exact integers (|entries| < 2^53), in self.corners order. Returns (ok, min_coeff, err_bound)."""
        D = self.D
        lo = np.asarray(lo, float); hi = np.asarray(hi, float)
        S = np.c_[3.0 * lo[None, :] + self.grid * (hi - lo)[None, :], np.full(len(self.grid), 3.0 * div)]   # exact ints
        SA = np.abs(S)
        samp = np.zeros(len(S)); samp_abs = np.zeros(len(S))
        for Wv, Y in zip(self.W, Ys):
            q = np.einsum("ij,jk,ik->i", S, Y, S)
            qa = np.einsum("ij,jk,ik->i", SA, np.abs(Y), SA)
            samp += Wv * q
            samp_abs += Wv * qa
        # error of the samples: |samp - exact| <= gamma(n_s) * samp_abs_exact, and samp_abs_exact <= samp_abs (1 + gamma(n_s))
        g_s = gamma(self.n_s)
        e_s = g_s * samp_abs * (1.0 + g_s)
        c = samp.reshape((4,) * D); ca = samp_abs.reshape((4,) * D); ce = e_s.reshape((4,) * D)
        for ax in range(D):
            c = np.moveaxis(np.tensordot(TB, c, axes=(1, ax)), 0, ax)
            ca = np.moveaxis(np.tensordot(TBA, ca, axes=(1, ax)), 0, ax)
            ce = np.moveaxis(np.tensordot(TBA, ce, axes=(1, ax)), 0, ax)
        # transform error: computed c differs from the exact transform of the computed samples by at most
        # gamma(n_t) * (|TB| x..x |TB|) |samples| <= gamma(n_t) * ca; propagated sample error <= ce (exact |TB| transform).
        g_t = gamma(self.n_t)
        err = (g_t * ca + ce) * (1.0 + 4.0 * g_t) * 1.0001 + 1e-300
        lowest = c - err
        return bool(np.min(lowest) > 0.0), float(np.min(c)), float(np.max(err))

# ====================================================================================================
# Verifier extension (this build): k=3 moments, D-dimensional nodes, a priori Cholesky bound,
# explicit cover trees.
# ====================================================================================================
U = 2.0 ** -53
PARS = {1: (1,), 3: (1, 3, 4), 5: (1, 3, 4, 6, 7)}
IDX = {1: 1, 2: 3, 3: 6}          # first moment index of harmonic k (k=1: 1 (2 = Im a1 is not a coordinate))


MARGINS_X = tuple(2.0 ** -e for e in range(22, 15, -1))    # 2^-22, 2^-21, ..., 2^-16: smallest first


def pd_factor_apriori(X, r_rowsum, margins=MARGINS_X):
    """If floating Cholesky of X - m I completes, the computed factor satisfies L L^T = X~ + dA with
    |dA| <= gamma_{n+1} |L||L|^T (Demmel; Higham, Accuracy and Stability, Thm 10.3), so for any symmetric K with
    |K - X| row sums <= r_rowsum:  K >= L L^T + (m - err) I,
    err = max r_rowsum + u max|X_ii - m| + 32 (n+1) u sum(L^2)   (32x the theorem's constant as a safety margin)."""
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    check(np.all(np.isfinite(r_rowsum)) and np.all(r_rowsum >= 0))
    rmax = float(np.max(r_rowsum)) * (1.0 + 1.0e-9) + 1.0e-100
    dmax = float(np.max(np.abs(np.diag(X)))) + 1.0
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        s2 = float(np.sum(L * L)) * (1.0 + 1.0e-6)
        err = rmax + 2.0 * U * dmax + 32.0 * (n + 1) * U * s2
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


class PrevSummaryX:
    """(b, v, norm, S=None) of stage j-2 needed to build stage j-1 (moment caps), incl. optional k=3."""

    def __init__(self, H, row, k3=None):
        b, _s, _w, u, v, _j, _l, _Fij = row
        self.b = scalar(b)
        self.v = {}; self.norm = {}; self.S = None
        N = H.N
        for k, co_raw in ((1, u), (2, v), (3, k3["coeff"] if k3 else None)):
            if co_raw is None: continue
            i = IDX[k]
            co = vec(co_raw)
            ix = H.ids[k]
            G = H.g[k]
            for ii in (0, 1):
                a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                self.v[i + ii] = a
                self.norm[i + ii] = a @ (G @ a)


class StageX:
    """Outer absorbing stage (526 Stage) with an optional k=3 profile k3 = {"coeff": [ints 2^-35], "m": int}."""

    def __init__(self, H, R_val, prev, row, k3=None):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2
        max_uv = H.d - 4
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 30 and H.K >= 6, "Stage deg")
        if k3 is not None:
            check(len(k3["coeff"]) <= max_uv and int(k3["m"]) > 0, "k3 spec")
        check(b > 2 ** 14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l), 3: scalar(int(k3["m"])) if k3 is not None else B(0.0)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1: N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0), 3: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5, 6, 7)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        prof = {1: u, 2: v, 3: k3["coeff"] if k3 is not None else []}
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2, 3):
                i = IDX[k]
                co = vec(prof[k]) if len(prof[k]) else vec([0])
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if k == 3 and not active:
                    patch(self.E, ix, ix, A); patch(self.A[5], ix, ix, A + R_val * C); patch(self.S, ix, ix, P * 0.5)
                    continue
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k >= 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v.get(i + ii)
                        e = a @ h
                        if ap is not None:
                            cross = h @ ap
                            e = e + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0 ** -23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = self.S + outer(z, scatter(gw, d + 1, H.ids[0])).sym() + outer(z, z) * (0.5 * (ww - b * b))
        self.target = self.S + outer(z, z) * (0.5 * (b * b - goal * goal))
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= min(len(ix), 10) and abs(k_code) <= 4)
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def reduce_form_x(Q, M, r, rho):
    """Tail deduction for full-space checks without moment charges (stage 1 / diffusion endpoint)."""
    return reduce_form(Q, M, r, rho, B(0.0), B(0.0))


def certify_nodes_x(stage, prev, tier_nodes, bounds, D, mu=200.0, apriori=True):
    """Certify vertices of a D-dimensional moment grid on one truncation tier (generalised 526 certify_nodes_on_tier).
    For each node t: M_t(z) >= ell(z)^T Y_t ell(z) for all z, with ell = (t-coordinates, homogeneous)."""
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    par = PARS[D]
    check(all(i in stage.ell for i in par), "moment rows for D")
    T_rows = [stage.ell[i] for i in par] + [stage.ell[5]]
    TT = B(np.stack([v.c for v in T_rows]), np.stack([v.r for v in T_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    TT = TT * B(scale)
    TTH = TT.H
    nd = D + 1
    mu_I = B(mu * np.eye(nd))
    mu_TtT = (TTH @ TT) * B(mu)
    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    Apar = [(stage.A[i].sym() * g2).sym() for i in par]
    Sp_s = (prev.S.sym() * g2).sym()
    G_s = (stage.target.sym() * g2).sym()

    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    Ap = [rowsums(M) for M in Apar]
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)
    G_c, G_rs, G_as, G_ars = rowsums(G_s)

    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh)[0]
    ixs = [H.ids[k_max - q] for q in range(3)]
    gks = [rowsums(H.g[k_max - q].sym()) for q in range(3)]
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    R_bnd0 = B(stage.R) * stage.bound[0]
    Rmb = {k: stage.R * stage.m[k] * stage.bound[k] for k in (1, 2, 3)}

    eps_cs = 2.0 ** -32
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    for spec in tier_nodes:
        pt_str, rho_str, shift_str = spec[:3]
        t = tuple(F(s_) for s_ in pt_str)
        rho = F(rho_str)
        sh_f = F(shift_str)
        check(len(t) == D and t[0] >= 0 and rho >= 0 and sh_f <= 0 and t not in bounds, "node spec")
        tr = [rational(x) for x in t]
        r_b = rational(rho)
        extra = -rational(sh_f)
        s_v = stage.s - extra
        check(s_v.lower() > 0, "positive rate")
        diff_sr = s_v - r_b
        c0_h = (diff_sr + R_bnd0) * 0.5 + stage.delta
        c0_v = (diff_sr.abs_upper_ball() + R_bnd0) * 0.5 + stage.delta
        tt = dict(zip(par, t))
        c1 = Rmb[1] * rational(tt.get(1, F(0)))
        c2 = Rmb[2] * exactroot(tt.get(3, F(0)) ** 2 + tt.get(4, F(0)) ** 2) if D >= 3 else B(0.0)
        c3 = Rmb[3] * exactroot(tt.get(6, F(0)) ** 2 + tt.get(7, F(0)) ** 2) if D >= 5 else B(0.0)
        c_tot = c1 + c2 + c3
        check((h_cap - c0_h - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0_v + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        np.copyto(K_c, A5_c)
        K_rs = A5_rs.copy()
        abs_acc = A5_as.copy()
        for x, (Mc, Mrs, Mas, Mars) in zip(tr, Ap):
            xc = float(x.c)
            if xc != 0.0 or float(x.r) != 0.0:
                K_c += xc * Mc
                K_rs += abs(xc) * Mrs + float(x.r) * Mars
                abs_acc += abs(xc) * Mas
        rc = float(r_b.c)
        if rc != 0.0:
            K_c += rc * Sp_c
        ec = float(extra.c)
        if ec != 0.0:
            K_c += ec * G_c
        K_rs = (K_rs + abs(rc) * Sp_rs + float(r_b.r) * Sp_ars + abs(ec) * G_rs + float(extra.r) * G_ars
                + (12.0 * EPS) * (abs_acc + abs(rc) * Sp_as + abs(ec) * G_as)) * (1.0 + 16.0 * EPS) + pad_row

        charges = (c_tot, c2 + c3, c3)
        for q in range(3):
            cq = charges[q]
            cq_c, cq_r = float(cq.c), float(cq.r)
            if cq_c == 0.0 and cq_r == 0.0:
                continue
            ix = ixs[q]
            gc, grs, gas, gars = gks[q]
            K_c[np.ix_(ix, ix)] -= cq_c * gc
            K_rs[ix] += (cq_c * grs + cq_r * gars + (3.0 * EPS) * cq_c * gas) * (1.0 + 8.0 * EPS) + \
                EPS * np.sum(np.abs(K_c[ix]), axis=1)

        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        # margins are tried smallest first (each one valid on its own: K >= L L^T + gamma I with gamma > 0); a larger
        # one is used only if the factorisation, the a priori error bound or the Schur residual check fails
        done = False
        for i_m in range(len(MARGINS_X)):
            try:
                if apriori:
                    L, gamma = pd_factor_apriori(K_c, K_rs, margins=MARGINS_X[i_m:i_m + 1])
                else:
                    L, gamma = pd_factor_rowsum(K_c, K_rs, margins=MARGINS_X[i_m:i_m + 1])
                Z = solve_lower_blocked(L, TTH.c, bs=64)
                E_ball = TTH - B(L) @ B(Z)
                E_abs = np.abs(E_ball.c) + E_ball.r
                e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

                S_ball = B(Z).H @ B(Z)
                S_c = 0.5 * (S_ball.c + S_ball.c.T)
                W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
                Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(nd)
                Y_int = np.array([[round(float(val) * Y_SCALE) for val in row] for row in Y_cand], dtype=object)
                for i in range(nd):
                    for j_i in range(i + 1, nd):
                        Y_int[j_i, i] = Y_int[i, j_i]
                check(all(abs(v_) < 2 ** 53 for row in Y_int for v_ in row), "Y_int float64 exactness")

                W_ball = B(np.array(Y_int, dtype=float) * (2.0 ** -28)) + mu_I
                pd_factor(W_ball, margins=(2.0 ** -10, 2.0 ** -15, 2.0 ** -20, 2.0 ** -25))
                pd_factor(W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
                          margins=(2.0 ** -24, 2.0 ** -28, 2.0 ** -32, 2.0 ** -36, 2.0 ** -40))
                W_abs = np.abs(W_ball.c) + W_ball.r
                W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
                if not inv_eps_fac * e_E_sq * W_fro_u < gamma: continue
                bounds[t] = Y_int; done = True; break

            except ArithmeticError:
                continue
        check(done, "node certification failed at every margin")


DOMAINS = {1: ([0], [1]), 3: ([0, -1, 0], [1, 1, 1]), 5: ([0, -1, 0, -1, -1], [1, 1, 1, 1, 1])}


def check_cover_tree(D, bounds, tree):
    """Moment cover of the D-dim domain (box DOMAINS[D] intersected with the closed unit ball) by the leaves of an
    explicit split tree. tree: string, DFS order over boxes meeting the ball: 'L' = leaf (Bernstein check),
    a digit q = split axis q into halves (lower half first). Boxes not meeting the ball are skipped (no token).
    Box: per-axis integer endpoints at per-axis dyadic depth. Returns the number of leaves."""
    lo0, hi0 = DOMAINS[D]
    bc = BoxChecker(D)
    pos = [0]
    leaves = [0]

    def meets_ball(lo, hi, dep):
        # nearest point of the box to the origin, exact rationals
        s = F(0)
        for l_, h_, d_ in zip(lo, hi, dep):
            q = max(0, l_, -h_)
            s += F(q * q, 4 ** d_)
        return s <= 1

    def visit(lo, hi, dep):
        if not meets_ball(lo, hi, dep):
            return
        check(pos[0] < len(tree), "cover tree truncated")
        tok = tree[pos[0]]; pos[0] += 1
        if tok == "L":
            dm = max(dep)
            div = 2 ** dm
            los = [l_ * 2 ** (dm - d_) for l_, d_ in zip(lo, dep)]
            his = [h_ * 2 ** (dm - d_) for h_, d_ in zip(hi, dep)]
            Ys = []
            for bits in bc.corners:
                v = tuple(F(h_ if b_ else l_, 2 ** d_) for b_, l_, h_, d_ in zip(bits, lo, hi, dep))
                check(v in bounds, "cover corner not certified")
                Ys.append(np.array(bounds[v], dtype=float))
            ok, cmin, err = bc.check(los, his, div, Ys)
            check(ok, "bernstein leaf failed")
            leaves[0] += 1
            return
        q = int(tok)
        check(0 <= q < D, "split axis")
        check(dep[q] < 40, "depth")
        lo2 = list(lo); hi2 = list(hi); dep2 = list(dep)
        lo2[q] *= 2; hi2[q] *= 2; dep2[q] += 1
        mid = lo2[q] + (hi2[q] - lo2[q]) // 2
        a_hi = list(hi2); a_hi[q] = mid
        b_lo = list(lo2); b_lo[q] = mid
        visit(lo2, a_hi, dep2)
        visit(b_lo, hi2, dep2)

    visit(list(lo0), list(hi0), [0] * D)
    check(pos[0] == len(tree), "cover tree has unused tokens")
    return leaves[0]


TIERS_X = TIERS


def verify_all_x(data, log=None):
    """Driver: inner basin (526 verify_basin), then each outer stage. Stage spec:
    {"row": [...], "D": 1|3|5 (default 3), "k3": optional, "nodes": [[pt, rho, shift, tier], ...], "tree": optional,
     "rhos": legacy 526 stage-2 endpoint form, "R_stage": optional integer R_j >= R at which the stage is certified}."""
    import sys, time
    log = log or (lambda s: print(s, file=sys.stderr, flush=True))
    t0 = time.time()
    check(np.finfo(np.float64).eps == 2.0 ** -52)
    R = int(data["R"])
    check(R >= 500, "R range")
    basin = data["basin"]
    H_basin = Forms(41, 9, 17)
    n_in = verify_basin(H_basin, R, basin)
    del H_basin
    log(f"Local region {basin['radius']} ({n_in} stress inequalities) {time.time() - t0:.2f}s")
    forms_tiers = [Forms(*spec) for spec in TIERS_X]
    chain = data["chain"]
    n_stages = len(chain)
    check(n_stages >= 4, "chain length")
    radius_f = F(basin["radius"])
    zero_b = B(0.0)
    count = 0
    k3_of = [spec.get("k3") for spec in chain]
    for idx, spec in enumerate(chain, 1):
        is_last = idx == n_stages
        prev_row = chain[idx - 2]["row"] if idx >= 2 else None
        # A stage may be certified at its own Reynolds number R_j >= R: its inequality then holds for every
        # r in (0, R_j], in particular for every r in (0, R] (README, "Evolution, functionals, and induction").
        R_j = int(spec.get("R_stage", R))
        check(R_j >= R, "stage Reynolds number below R")
        if idx == 1:
            check(spec["row"][5:7] == [0, 0] and k3_of[0] is None, "stage 1 zero moments")
            H_use = forms_tiers[2]
            st = StageX(H_use, R_j, None, spec["row"])
            pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
            pd(reduce_form(st, st.A[5], B(R_j), zero_b, zero_b, zero_b))
            del st
            log(f"Stage 1 (no moments, R_j={R_j}): tail-reduced forms positive definite at r = 0 and r = R_j "
                f"({time.time() - t0:.2f}s)")
        elif "rhos" in spec:
            # legacy 526 stage-2 form: full PD at the endpoints x = 0, 1
            check(idx == 2 and spec["row"][6] == 0 and len(spec["rhos"]) == 2 and k3_of[1] is None, "stage 2 spec")
            H_use = forms_tiers[2]
            st_prev = StageX(H_use, R_j, None, prev_row)
            st = StageX(H_use, R_j, st_prev, spec["row"])
            pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
            for x, rho in zip((0, 1), spec["rhos"]):
                check(F(rho) >= 0)
                rb = rational(F(rho))
                mat = st.A[5] + st.A[1] * x + st_prev.S * rb
                charge = R_j * st.m[1] * st.bound[1] * x
                pd(reduce_form(st, mat, B(R_j), rb, charge, zero_b))
            del st, st_prev
        else:
            D = int(spec.get("D", 3))
            check(D in (1, 3, 5), "stage dimension")
            check((D == 5) == (k3_of[idx - 1] is not None), "k3 iff D=5")
            check(D != 1 or (spec["row"][6] == 0), "D=1 has no k=2 moment")
            by_tier = {0: [], 1: [], 2: []}
            for nd in spec["nodes"]:
                pt_s, rho_s, sh_s = nd[:3]
                t_id = nd[3] if len(nd) == 4 else 0
                check(t_id in (0, 1, 2), "tier id")
                by_tier[t_id].append((pt_s, rho_s, sh_s))
            bounds = {}
            diff_checked = False
            for t_id in (0, 1, 2):
                tnodes = by_tier[t_id]
                if not tnodes and (diff_checked or t_id < 2):
                    continue
                H_t = forms_tiers[t_id]
                light = PrevSummaryX(H_t, chain[idx - 3]["row"], k3_of[idx - 3]) if idx >= 3 else None
                st_prev = StageX(H_t, R_j, light, prev_row, k3=k3_of[idx - 2])
                st = StageX(H_t, R_j, st_prev, spec["row"], k3=k3_of[idx - 1])
                if is_last:
                    H_in_t = build_H_in(H_t, basin["modes"])
                    direct_entry(st, H_in_t, radius_f)
                    del H_in_t
                if not diff_checked:
                    pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
                    diff_checked = True
                if tnodes:
                    certify_nodes_x(st, st_prev, tnodes, bounds, D)
                del st, st_prev, light
            check(diff_checked, "diffusion check missing")
            if "tree" in spec:
                leaves = check_cover_tree(D, bounds, spec["tree"])
            else:
                check(D == 3, "implicit cover only in 3D")
                leaves = check_moment_cover(bounds)
            count += len(bounds)
            log(f"Stage {idx} ({'direct_entry' if is_last else 'absorb'}, D={D}, R_j={R_j}): {len(bounds)} nodes, {leaves} leaves, "
                f"tiers={[len(by_tier[k]) for k in (0, 1, 2)]} ({time.time() - t0:.2f}s)")
            del bounds
    log(f"Total {count} nodes verified in {time.time() - t0:.2f}s")
    return R

# ====================================================================================================
# Driver.
# ====================================================================================================
def main():
    data = json.loads(lzma.decompress(base64.b64decode(PAYLOAD)))
    R = verify_all_x(data)
    print(json.dumps({"interval": ["0", str(F(1, R))]}))

PAYLOAD = """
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
"""

if __name__ == "__main__":
    main()
