# Coverage Map: Paper to Lean

This guide maps the PDF of *Exponential growth of peak curvature for $C^2$ isometric immersions of
hyperbolic disks* ([arXiv:2612.40212](https://arxiv.org/abs/2612.40212)) to the exact Lean 4
declarations under [`QHTSmooth/SquareEstimate/`](QHTSmooth/SquareEstimate/) (all in namespace
`QHTSmooth`).

For commit pins, SHA-256 checksums, CI run links, and review history, see
[PROVENANCE.md](PROVENANCE.md).

---

## Section-by-Section Map

### §§1–2. Constant-Curvature Rectangle and Square Estimates

| PDF reference (LaTeX label) | Plain-math content | Lean declaration(s) |
|---|---|---|
| §1 (`eq:H`), §2 (`eq:one-sided-law`) | Closed rectangle, 4-corner increment, `RectIdentity`, `OneSidedLaw`, `AngleIn`; equality implies the one-sided law with $w_0 = 1$ | [`Defs.lean`](QHTSmooth/SquareEstimate/Defs.lean#L28) (`rect`, `incr`, `IsSubrect`, `RectIdentity`, `OneSidedLaw`, `AngleIn`), [`oneSidedLaw_of_rectIdentity`](QHTSmooth/SquareEstimate/Increment.lean#L32) |
| **Lemma 2.3** (`lem:product`, `eq:product`) | Compact product sets of measures $\ge s_1/(8N)$ and $s_2/8$ with angle $\le 3\pi/4$ after reflection/supplement, for $2\pi/N + 3\eta \le \pi/4$ | [`productSelection_of_incr_ge`](QHTSmooth/SquareEstimate/Product.lean#L197), [`incr_reflSupp`](QHTSmooth/SquareEstimate/Product.lean#L72), [`productSelection`](QHTSmooth/SquareEstimate/Product.lean#L273) |
| **Lemma 2.4** (`lem:endpoint-averaging`, `eq:vc-flux`, `eq:endpoint-law`) | Flux definition and endpoint-averaging shell estimate with factor $A_0/(\delta_1\delta_2) + B_0/\delta_1 + B_0/\delta_2$ | [`flux`](QHTSmooth/SquareEstimate/Flux.lean#L17), [`FluxLaw`](QHTSmooth/SquareEstimate/Flux.lean#L22), [`endpoint_averaging`](QHTSmooth/SquareEstimate/Endpoint.lean#L146) |
| §2.3 (`eq:endpoint-step`, `eq:endpoint-iteration`) | Doubling iteration yielding an inner rectangle with side lengths $\ge m_i/2$ when $q(h) \le 1$ | [`cut`](QHTSmooth/SquareEstimate/Iteration.lean#L48), [`endpoint_iteration`](QHTSmooth/SquareEstimate/Iteration.lean#L98) |
| **Proposition 2.2** (`thm:one-sided`, `eq:constants`) | $\varepsilon \le C \exp(-\alpha\sqrt{w_0 s_1 s_2})$ | [`one_sided_estimate_ea`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L28) |
| **Proposition 2.1** (`thm:square`) | $\varepsilon \le C \exp(-\alpha s)$ with $C > 1$, $\alpha > 0$ | [`square_estimate_ea`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L155), [`constants_ea_ok`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L145) |

Constants: $\theta = \frac{3\pi}{4}$ ([`theta`](QHTSmooth/SquareEstimate/Defs.lean#L83)),
$c_\theta = \frac{\sin\theta}{\theta}$ ([`cTheta`](QHTSmooth/SquareEstimate/Defs.lean#L86)),
$C = 2048\pi$, and $\alpha = \frac{(\log 2)\sqrt{c_\theta}}{8\sqrt{512}}$.

### §3. Transfer to the Constant-Curvature Disk

| PDF reference (LaTeX label) | Plain-math content | Lean declaration(s) |
|---|---|---|
| **Theorem 1** (`thm:disk`) | $M \ge C^{-1} e^{\alpha R}$ for finite positive $M$, conditional on `DiskSquares R M` | [`DiskSquares`](QHTSmooth/SquareEstimate/Disk.lean#L30), [`disk_estimate_of_squares_ea`](QHTSmooth/SquareEstimate/Disk.lean#L72) |

### §4. Variable Negative Curvature

Here $r = \frac{1}{8}\min\{R, L^{-1}\}$, with the convention $r = R/8$ when $L = 0$, encoded by
[`vcScale`](QHTSmooth/SquareEstimate/VCExp.lean#L179).

| PDF reference (LaTeX label) | Plain-math content | Lean declaration(s) |
|---|---|---|
| §4.3 (`eq:vc-quadratic`) | $M/\kappa \ge (\kappa r)^2 / (2\pi + 1)$ from full-square `VCSquare` data ($s = 2r$) | [`vc_quadratic_square`](QHTSmooth/SquareEstimate/VCQuadratic.lean#L16), [`vc_quadratic_of_square`](QHTSmooth/SquareEstimate/VCQuadratic.lean#L42) |
| **Theorem 2** (`prop:vc-exp`, `eq:vc-exp`) | $M/\kappa \ge \frac{1}{2}\exp\!\bigl((\log 2)\,\kappa r / 2^{15}\bigr)$ from inner-square `VCSquare` data ($s = r/4$) | [`VCSquare`](QHTSmooth/SquareEstimate/ProductVC.lean#L33), [`productSelectionVC`](QHTSmooth/SquareEstimate/ProductVC.lean#L158), [`vc_exp_square`](QHTSmooth/SquareEstimate/VCExp.lean#L44), [`vc_exp_of_square`](QHTSmooth/SquareEstimate/VCExp.lean#L199) |
| **Corollary 4.2** (`cor:vc-subdisks`) | $M \ge \frac{1}{2}\sup_B \kappa_B \exp\!\bigl((\log 2)\,\kappa_B r_B / 2^{15}\bigr)$ (also proves the family is bounded above) | [`vc_subdisks_of_squares`](QHTSmooth/SquareEstimate/VCExp.lean#L210) |

The disk wrappers assume finite positive peak curvature $M$ (the infinite-peak case is immediate in
the paper). For an empty subdisk family in Corollary 4.2, Lean's real-valued supremum defaults to
$0$.

### Appendix A. $C^1$ Stokes and Mixed Derivatives

| PDF reference (LaTeX label) | Plain-math content | Lean declaration(s) |
|---|---|---|
| Appendix A (`eq:C1-stokes`) | Scalar $C^1$ Stokes identity on a closed nondegenerate rectangle $[a,b]\times[c,d]$: four counterclockwise edge integrals of $g\,df$ equal $\int_a^b\int_c^d (g_u f_v - g_v f_u)\,dv\,du$, assuming $f,g$ are $C^1$ only on an open neighborhood $U \supseteq [a,b]\times[c,d]$ | [`rectangle_stokes_of_contDiffOn_one`](QHTSmooth/SquareEstimate/StokesC1Local.lean#L12) |
| Appendix A (1-form corollary) | Finite-sum pullback corollary for a locally $C^1$ map $F$ into $\mathbb{R}^m$ and globally smooth 1-form coefficients $A_i$, with area density $F^*(d\alpha)$ | [`rectangle_pullback_stokes`](QHTSmooth/SquareEstimate/StokesPullback.lean#L28) |
| Appendix A.2 (after `eq:cross`) | On an open rectangle $(a,b)\times(c,d)$, a $C^1$ Banach-space-valued map $X$ and continuous $F$ satisfying $\Delta_P X = \int_P F$ on every closed subrectangle have both classical mixed derivatives $\partial_v X_u = \partial_u X_v = F$ continuously | [`thin_rectangle_mixed_derivatives`](QHTSmooth/SquareEstimate/ThinRectangle.lean#L102) |

The Stokes theorems prove compact extension, convolution control of first derivatives, and limit
passage internally using actual `fderiv` evaluations (including on the boundary), with no
approximation, rectangle-law, or second-derivative hypothesis.

---

## Explicit Geometric Hypotheses (Not Lean Axioms)

These are ordinary Lean propositions passed as explicit hypotheses to the conditional theorems:

- **[`DiskSquares R M`](QHTSmooth/SquareEstimate/Disk.lean#L30):** For every $0 < L < R/2$, there
  exists a continuous angle $\omega : [0, 2L]^2 \to (0, \pi)$ satisfying the signed rectangle
  identity $\Delta_P \omega = \int_P \sin\omega$ on every closed subrectangle $P \subseteq [0,2L]^2$
  and $\sin\omega \ge 1/M$ pointwise.
- **[`VCSquare s κ L M ω ψ H J`](QHTSmooth/SquareEstimate/ProductVC.lean#L33):** Continuous data on
  $[0,s]^2$ with $0 < \omega < \pi$, the variable-curvature signed rectangle law, pointwise bounds
  $|H|, |J| \le L$ and $|H|, |J| \le L\psi/\kappa^2$, and lower bounds $\psi \ge (\kappa^2/4)\sin\omega$
  and $\sin\omega \ge \kappa/M$.
- **Subdisk corollary inputs:** `VCSquare` on each eligible subdisk, positive finite local peak
  bounds $M_B$, and restriction monotonicity $M_B \le M$.

### What Remains Paper-Only

The Lean formalization does **not** prove:
- construction of asymptotic Chebyshev charts or characteristic squares inside an immersed disk;
- the Gauss/Codazzi, Lelieuvre, Hazzidakis, and Gauss–Bonnet derivations that produce `DiskSquares`
  and `VCSquare` (or the rectangle law assumed by `thin_rectangle_mixed_derivatives`);
- the illustrative immersions (Examples 1–3) or the elementary constant-curvature quadratic
  comparison.

For the three Appendix A applications of $C^1$ Stokes:
- **Gauss (A.1):** take $F = (E_1, E_2)$ and $\alpha(a,b) = b \cdot da$.
- **Lelieuvre (A.2):** each component of $\nu \times d\nu$ is a difference of two scalar forms,
  giving area density $2\nu_u \times \nu_v$ (matching `eq:cross`).
- **Hazzidakis (A.3), localization note:** $\eta = d\sigma/\tau$ is smooth only on $\{\tau > 0\}$,
  not on all of $\mathbb{R}^2$. Apply the **scalar** local theorem with $f = \sigma$, $g = 1/\tau$
  (or smoothly localize the coefficients near the compact chart image); the global-coefficient
  corollary does not directly take the unlocalized $\eta$.

---

## Retained Legacy Files

An earlier compression/test-function proof of the constant-curvature estimate (with different
constants) remains in the tree for reproducibility and comparison, and is **not** part of the
current paper's proof path: `Chord.lean`, `Compression.lean`, `DiffQuot.lean`, `Endgame.lean`,
`Main.lean`, `Open.lean`, `Quantile.lean`, `Rescale.lean`, `Steps.lean`, `TestFn.lean`, and
`disk_estimate_of_squares` in `Disk.lean`. The Stokes proof helpers live in `StokesApprox.lean`,
`StokesC1.lean`, `StokesLimit.lean`, `StokesLocal.lean`, and `StokesSmooth.lean`.
