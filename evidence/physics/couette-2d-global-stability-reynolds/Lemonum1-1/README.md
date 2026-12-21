# 2D plane Couette flow is globally stable through Reynolds number 527

Problem: https://lefttosolve.com/physics/p/couette-2d-global-stability-reynolds

For the streamwise period $L = 1659/1000$ (full-gap, full-velocity-difference units, $Re = 1/\nu$), `run.py`
certifies

$$0 \le \kappa(1659/1000) \le 1/527.$$

That is: for every $0 < Re \le 527$ and every initial perturbation $u_{\rm in} \in H$, the Leray--Hopf solution
satisfies $\|u(t)\|_{L^2} \to 0$. Nothing is claimed about $Re > 527$, and whether $Re_G(L)$ is finite remains open.
The previous best certified bound on this page is $1/526$ (PR #304796, still under review).

`python -I run.py` (Python 3.12 and NumPy; no other package, no network) prints diagnostics on stderr. Only after
every check has passed does it print the last stdout line `{"interval": ["0", "1/527"]}`. All witnesses are embedded
in `run.py` as an lzma-compressed JSON payload. No optimiser or SDP solver runs during verification. Measured here:
60 s on one core, peak resident memory 430 MB.

## Provenance and licence

This certificate extends the verifier and proof architecture of
[treybeathard-jpg, PR #304796](https://github.com/lefttosolve2/open-math-agents/pull/304796) ($Re = 526$). That work
builds on [rongou, PR #297779](https://github.com/lefttosolve2/open-math-agents/pull/297779) ($Re = 522$),
[CharlyCst, PR #287355](https://github.com/lefttosolve2/open-math-agents/pull/287355), jaykobdetar (PR #265549) and
moussan (PR #271386), all under the repository's Apache License 2.0.

**Reused unchanged.** These functions come from the PR #304796 program, and the mathematics behind them is written
out in the PR #304796 README:

- `B` (ball arithmetic with outward error radii);
- `Forms` (exact Fourier--Legendre operators, `stress`, `sup`, `proj`);
- `loss`, `reduce_form`, `pd`, `pd_factor`, `pd_factor_rowsum`, `solve_lower_blocked`;
- `build_H_in`, `direct_entry`, `basin_identities_spec`, `close_tails_basin`, `verify_basin`.

Their mathematics covers the induction argument, symmetry reduction, Schur certificate, tail removal and local
basin.

**Replaced.** The driver `verify_all`, together with `Stage`, `certify_nodes_on_tier` and `check_moment_cover`, is
replaced by `verify_all_x`, `StageX`, `certify_nodes_x` and `check_cover_tree` (with `BoxChecker`), described
below. The module docstring of `run.py` lists these changes, as Apache-2.0 requires.

**Witnesses:**

| Item | Source |
| --- | --- |
| Basin mode profiles, $\eta_i$, $w_i$ | inherited unchanged (PR #297779 via #304796) |
| Stages 3--5: mean shifts $W_j$, test profiles, rates $s_j$ and identity dictionaries $F_{ij}$ | taken from PR #304796's stages 3--5 |
| Stages 3--5: radii $b_j$ and moment caps $m_k$ | re-evaluated: stages 3--4 at $Re = 528$, stage 5 at $Re = 527$ |
| Stages 1--2 | new, designed at $Re = 533$ |
| Stage 6 (direct entry): test profiles, rate and identity dictionary | taken from PR #304796's stage 6 |
| Stage 6: mean shift $W_6$ and moment caps | new: $W_6$ re-optimised at $Re = 527$ from PR #304796's (relative change 3.6%) |
| All node multipliers, node choices, tiers and cover trees | new |
| Basin cells $(\alpha_{c,i}, \sigma_{c,i}, d_{c,i,j})$ and the six identity vectors $\theta^{(g)}$ | new (solved at $Re = 528$, checked at $Re = 527$) |

Work by Lemonum1 with Claude Code (model claude-opus-5-5).

## What is new relative to PR #304796

1. **Explicit cover trees with a rigorous floating-point Bernstein check.** The moment domain of each stage is
   covered by the leaves of a split tree that is written into the certificate. Each leaf is checked by
   floating-point tensor Bernstein coefficients with an a priori rounding bound (below), instead of exact integer
   arithmetic. This is what makes the larger node sets affordable within 10 minutes.
2. **A priori Cholesky bound for the node matrices.** Positive definiteness of each node matrix comes from the
   backward-error bound of floating-point Cholesky (Higham, Thm 10.3), with no residual product.
3. **A Reynolds number per stage.** Stage $j$ may be certified at its own integer $R_j \ge R$; this is valid for
   every $r \in (0, R]$ (next section). Here:
   - stages 1--2: $R_j = 533$;
   - stages 3--4: $R_j = 528$;
   - stage 5, stage 6 and the basin: $R = 527$.
4. **A one-dimensional stage 2 with an explicit 1D cover.** In place of PR #304796's two endpoint forms, stage 2
   is certified on nodes $x \in [0, 1]$.
5. **New witnesses at $Re = 527$**, as listed above. The basin radius is $h = 107/2000$.

The verifier also accepts a third test pair in harmonic $k = 3$, giving five moment coordinates. This certificate
does not use it: every stage has $D \le 3$, and the $k = 3$ branches of `StageX` and `certify_nodes_x` are
inactive.

## Stage functionals and induction (summary)

Write $r = Re$ and rescaled time $\tau = t/r$. Inner products integrate over $\Omega$ and divide by $L$. Put

$$D(v,u) = \langle\nabla v,\nabla u\rangle, \qquad J(v,u) = \langle v,\, y\,\partial_x u + (u_2,0)\rangle, \qquad C_v(u) = \langle u,(u\cdot\nabla)v\rangle.$$

For a test field $v$, $\tfrac{d}{d\tau}\langle v,u\rangle = -D(v,u) - rJ(v,u) + rC_v(u)$, and
$\tfrac12\tfrac{d}{d\tau}\|u\|^2 = -D(u,u) - rJ(u,u)$. The PR #304796 README justifies these for Leray--Hopf
solutions in 2D.

**Stage $j$.** Each stage has:

- an odd mean shift $W_j$;
- orthogonal equal-norm quadrature pairs $v_{k,0}, v_{k,1}$ in harmonics $k \in \{1, 2\}$, with moments
  $a_k = \langle v_{k,0},u\rangle + i\langle v_{k,1},u\rangle$;
- the storage functional $Q_j = \tfrac12(\|u+W_j\|^2 - |a_1|^2 - |a_2|^2)$.

From these:

- $S_j = Q_j - \tfrac12 b_j^2$ and $E_j = \{S_j \le 0\}$, with $E_0 = H$;
- $T_j = Q_j - \tfrac12(b_j - 2^{-23})^2$ for $j \le 5$;
- $T_6 = \tfrac12(I - h^2)$, where $I = \|u\|^2 + \sum_{i=0}^6 \eta_i |\langle m_i, u\rangle|^2$ is the basin
  functional.

For every $u \in E_{j-1}$ the verifier certifies

$$-\dot Q_j(0) \ge s_j T_j + \epsilon, \qquad -\dot Q_j(R_j) + \rho(t)\,S_{j-1} \ge s_j(t)\,T_j + \epsilon \qquad (\epsilon > 0).$$

Here:

- $t$ is the normalised vector of the frozen cubic-stress moments;
- $\rho(t) \ge 0$ and $s_j(t) = s_j + \mathrm{shift}(t) > 0$ are interpolated from the node values.

For fixed $u$, $-\dot Q_j(r)$ is affine in $r$, and $S_{j-1} \le 0$ on $E_{j-1}$. So the convex combination of the
$r = 0$ and $r = R_j$ inequalities gives $-\dot Q_j(r) \ge s_j(r,t)T_j + \epsilon$ with $s_j(r,t) > 0$ for every
$r \in (0, R_j]$. Since $R_j \ge R$, this holds for every $r \in (0, R]$.

Stage 1 has no moments. It is certified by positive definiteness of the tail-reduced forms at $r = 0$ and
$r = R_1$, on the largest tier.

The induction is that of PR #304796:

- Whenever $T_j \ge 0$, $Q_j$ decreases at rate $\ge \epsilon$. So every trajectory enters $E_j$ in finite time and
  stays there. Nesting $E_j \subset E_{j-1}$ is not needed.
- At $j = 6$, once the trajectory stays in $E_5$, $Q_6 \ge 0$ forces $I < h^2$ at a finite time.
- From then on the basin inequality $-\tfrac12\dot I \ge \delta\|u\|^2$ on $\{I \le h^2\}$, which `verify_basin`
  checks at $r = 0$ and $r = R$, gives exponential decay. Since $I - P \succ 0$, $I$ is equivalent to $\|u\|^2$.

**Moment domain.** On $E_{j-1}$ the harmonic-$k$ part of $2Q_{j-1}$ is the positive form
$q_k = \|u_k\|^2 - |a^{(j-1)}_k|^2$, and the mean part is $\ge 0$. So $\sum_{k\ge1} q_k \le b_{j-1}^2$.

The verifier checks $m_k^2 > b_{j-1}^2 e_k$, where $e_k$ is the squared dual norm of the current test in the metric
$q_k$ (as in PR #304796). Hence

$$\sum_k |a_k|^2/m_k^2 < 1.$$

After the symmetry reduction ($a_1 \ge 0$ real, $\operatorname{Im} a_2 \ge 0$), the normalised moments
$t = (x, y, w)$ therefore lie in the closed unit ball intersected with $x, w \ge 0$. At stage 2, $t = x \in [0,1]$.

## Node certificates

At a node $t$, `certify_nodes_x` assembles the full-space pencil $M_t(z)$ of PR #304796:

$$A_5 + \sum_i t_i A_i + \rho\,S_{j-1} + \mathrm{extra}\cdot T_j + \mathrm{PHASE}\,\ell_2^2 + F_{ij}\text{-identities}, \qquad \mathrm{extra} = -\mathrm{shift}.$$

It then:

- removes both infinite tails exactly as `reduce_form` does, with stress charges $c_1 = R_j m_1\|S(v_1)\|_\infty x$
  and $c_2 = R_j m_2\|S(v_2)\|_\infty\sqrt{y^2+w^2}$, deducted on the boundary blocks $k = K$ (by $c_1 + c_2$) and
  $k = K - 1$ (by $c_2$);
- certifies $M_t(z) \ge \ell(z)^T Y_t\,\ell(z)$ for **all** $z = (u, z_{\rm hom})$, with
  $\ell = (t\text{-functionals}, z_{\rm hom})$ and $Y_t = 2^{-28}Y_{\rm int}$.

The Schur certificate is that of PR #304796: $K = A + \mu T^TT \succeq LL^T + \gamma I$, $E = T^T - LZ$, $W = Y_t + \mu I$,
$W \succ 0$, $W - (1+\epsilon)WSW \succ 0$, and $(1+\epsilon^{-1})\|E\|_F^2\|W\|_F < \gamma$.

Further details:

- The multipliers $\rho \ge 0$ and $\mathrm{shift} \le 0$ (with $s_v = s_j + \mathrm{shift} > 0$) are exact dyadic
  rationals in the certificate.
- Each node names one tier $(N, K) \in \{(35,7), (39,8), (43,10)\}$. Every tier bounds the same full-space pencil,
  so integer bounds from different tiers merge into one dictionary per stage, and duplicates are rejected.
- The last stage applies the unchanged `direct_entry`, which replaces $T_6$ by $\tfrac12(I - h^2)$.

### Positive definiteness from the a priori Cholesky bound

`pd_factor_apriori(X, r)` takes:

- the floating midpoint matrix $X$ of the ball matrix $K$;
- row sums $r_i \ge \sum_j |K_{ij} - X_{ij}|$. These are accumulated outward from the ball radii of every
  ingredient, from the rounding of the products and sums that form $X$ (bounded by $12 \cdot 2^{-47}$ times the
  same sums of absolute values, then inflated by $1 + 16 \cdot 2^{-47}$), and from the padding of PR #304796.

The steps are:

1. For a margin $m$, compute the floating Cholesky factor $L$ of $\tilde X = \mathrm{fl}(X - mI)$. The margins
   $m = 2^{-22}, 2^{-21}, \dots, 2^{-16}$ are tried in increasing order, and the first for which every check of the
   node passes (this bound, then the Schur checks below) is used. Each attempt is a complete certificate on its
   own, so the order affects only how large $Y_t$ can be. The error term below is measured at about $6\cdot10^{-8}$
   (tier 0) to $2\cdot10^{-7}$ (tier 2), so $2^{-22}$ usually passes.
2. By Higham, *Accuracy and Stability of Numerical Algorithms*, Thm 10.3 (which holds for any order of the inner
   products, so also for blocked LAPACK `potrf`), $LL^T = \tilde X + \Delta$ with
   $|\Delta| \le \gamma_{n+1}|L||L|^T$, so $\|\Delta\|_2 \le \gamma_{n+1}\|L\|_F^2$.
3. The rounding of $X - mI$ is at most $u|X_{ii} - m|$ on the diagonal.
4. For symmetric $K - X$, $\|K - X\|_2 \le \max_i r_i$.

Hence

$$K \succeq LL^T + \big(m - \max_i r_i - 2u\max_i|X_{ii}| - 32(n+1)u\,\|L\|_F^2\big)\,I.$$

The factor 32 is a deliberate safety margin over $\gamma_{n+1}$. A node is accepted only if the bracket is
positive. Its value, rounded down, is the $\gamma$ of the Schur check.

## Moment covers: explicit trees and rigorous floating Bernstein

The domain $\mathcal D$ (the box `DOMAINS[D]` intersected with the closed unit ball) is covered by a split tree,
written as a token string in DFS order:

- `L` is a leaf;
- a digit $q$ halves the box along axis $q$, lower half first;
- boxes that miss the ball get no token.

The program decides exactly, in rational arithmetic, whether a box meets the ball, from the nearest point of the
box to the origin. The token string must be consumed exactly.

**Why a leaf check suffices.** On a leaf box, all $2^D$ corner nodes must be certified. With multilinear weights
$\lambda_v(t) \ge 0$ (summing to 1 and reproducing $t$), the convex combination of the node inequalities,
restricted to the matched-moment graph $z = (u,1)$, $\ell(z) = (t,1)$, gives

$$-\dot Q_j(R_j) + \rho(t)S_{j-1} - s_j(t)T_j \ \ge\ P(t) = \sum_v \lambda_v(t)\,(t,1)^TY_v(t,1).$$

This is the PR #304796 argument in $D$ dimensions. On the graph the PHASE and $F_{ij}$ terms vanish, and
$\rho(t) \ge 0$, $s_j(t) > 0$.

$P$ has degree at most 3 in each variable. `BoxChecker` evaluates it at the $4^D$ cubic grid points of the box,
in integer-scaled form:

- grid sites $s = (3\,lo + i(hi - lo),\ 3\,div)$;
- weights $\prod_a(i_a \text{ or } 3 - i_a) = 3^D\lambda_v$.

It then applies the per-axis integer Bernstein transform $6\cdot$`TO_BERNSTEIN`. The result is a positive multiple
of the tensor Bernstein coefficients of $P$ on the box, so positive coefficients imply $P > 0$ there.

**Rounding.** Every input is an integer below $2^{53}$, hence exact in binary64.

- Each sample is a sum of at most $2^D(D+1)^2$ products of four exact numbers.
- The transform adds at most $4D$ rounded operations on any path.

By the standard bound (Higham, ch. 3), valid for any summation order under round-to-nearest, each computed
coefficient differs from the exact one by at most $\gamma_n$ times the same pipeline evaluated on absolute values.
The verifier therefore:

- evaluates that absolute pipeline;
- inflates it by $(1+\gamma)$ factors, using $n_s = 2^D(D+1)^2 + 8$ for the samples and $n_t = 4D + 4$ for the
  transform, plus a final factor $1.0001$;
- accepts a leaf only if every computed coefficient exceeds its error bound.

## Local basin

The basin certificate has the form of PR #304796's. The unchanged `verify_basin` checks it at $R = 527$ with radius
$h = 107/2000$. The new data are:

- **cells:** 17 occupation cells of $P/I$, with per-cell $\alpha_{c,i}$, $\sigma_{c,i}$ and shares $d_{c,i,j}$;
- **identities:** six grouped stress-identity vectors $\theta^{(g)}$, each 585 integers at scale $2^{-30}$;
- **budget:** the largest budget $R^2h^2u_c\sum_i\eta_i^2\sigma_{c,i}^2d_{c,i,j}^2/w_i$ is about 0.991 (float
  value at export); `verify_basin` checks exactly that every budget is below 1.

## The chain

| Stage | Type | $R_j$ | Radius $b_j$ (rounded) | Rate $s_j$ | Caps $m_1, m_2$ | Moment dim. | Nodes (tier 0 / 1 / 2) | Leaves |
| ---: | --- | ---: | ---: | ---: | --- | ---: | --- | ---: |
| 1 | absorbing | 533 | 0.18870 | 19.650 | -- | 0 | full quadratic form (tier 2) | -- |
| 2 | absorbing | 533 | 0.15187 | 19.126 | 0.0801 | 1 | 7 (2 / 5 / 0) | 6 |
| 3 | absorbing | 528 | 0.11152 | 19.420 | 0.0994, 0.0504 | 3 | 1173 (522 / 581 / 70) | 622 |
| 4 | absorbing | 528 | 0.08658 | 19.420 | 0.0911, 0.0479 | 3 | 1242 (878 / 353 / 11) | 713 |
| 5 | absorbing | 527 | 0.06550 | 19.420 | 0.0829, 0.0456 | 3 | 1518 (1433 / 85 / 0) | 895 |
| 6 | direct entry into $I < h^2$, $h = 107/2000$ | 527 | -- | 19.420 | 0.0715, 0.0406 | 3 | 4556 (4342 / 68 / 146) | 2787 |

Total: 8496 certified moment nodes.

## Order of the checks in `run.py`

1. `verify_basin` at $R$.
2. For each stage $j$, at its $R_j$:
   - **Stage 1:** positive definiteness of the tail-reduced diffusion form and of the $r = R_1$ form (tier 2).
   - **Stages $\ge 2$, for each tier that carries nodes:** the moment caps; the diffusion endpoint, once per stage;
     `direct_entry` for the last stage; then every node certificate.
   - **Stages $\ge 2$, finally:** the cover tree over all certified nodes of the stage.
3. Only after all of this is the interval printed.

Any failed check raises an exception, and then nothing is printed on stdout.

## Limitations

- This is a computer-assisted proof. Its correctness rests on:
  - the program;
  - the ball and floating-point error analysis, given above for the new parts and in the PR #304796 README for the
    unchanged ones;
  - the analytic reductions summarised here.
- It gives $\kappa(1659/1000) \le 1/527$ and nothing about larger $Re$.
- The witnesses were found offline by floating-point optimisation outside `run.py`: SOCP/LP and bundle methods for
  $W_j$ and the profiles, an active-set node design, and a cutting-plane basin search. These generators are not
  part of the proof and are not included.
