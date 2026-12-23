# Statement-to-declaration map

Version 1.0.0 includes the analytical statements reviewed by
the author through December 23, 2026. The scalar C¹ rectangle identity and
finite-sum pullback Stokes statement were explicitly approved at development
commit `7f89cc11e27f016eb0513efc2a4ad272924e90cd`; that approval is recorded at
`dd5622b5c4e786f0d96b12cbdff757bf5d9cd2d3`. The approved Stokes source
snapshot `e85fa97ac69dd2857c69459bd2afd52a52ea9a8d` was pushed to GitHub
and verified on December 23, 2026. All declaration names are in namespace
QHTSmooth, under QHTSmooth/SquareEstimate/.

| Manuscript label | File | Declaration(s) / exact scope |
|---|---|---|
| eq:H; eq:one-sided-law | Defs, Increment | RectIdentity, OneSidedLaw, AngleIn, oneSidedLaw_of_rectIdentity (w₀ = 1) |
| lem:product; eq:product | Product | productSelection_of_incr_ge, incr_reflSupp, productSelection: compact selected sets, sizes ≥ s₁/(8N), s₂/8, angle ≤ 3π/4 after reflection/supplement, with 2π/N + 3η ≤ π/4 |
| eq:vc-flux; eq:endpoint-law; lem:endpoint-averaging | Flux, Endpoint | flux, FluxLaw, endpoint_averaging: shell estimate with coefficient A₀/(δ₁δ₂) + B₀/δ₁ + B₀/δ₂ |
| eq:endpoint-step; eq:endpoint-iteration | Iteration | cut, endpoint_iteration: doubling bound for an inner rectangle of side lengths ≥ mᵢ/2, assuming q(h) ≤ 1 |
| thm:one-sided; eq:constants | OneSidedEA | one_sided_estimate_ea: ε ≤ C exp(−α√(w₀s₁s₂)) |
| thm:square | OneSidedEA | square_estimate_ea, constants_ea_ok: ε ≤ C exp(−αs), with C > 1, α > 0 |
| thm:disk | Disk | disk_estimate_of_squares_ea: C⁻¹ exp(αR) ≤ M, conditional on DiskSquares R M |
| eq:vc-quadratic | VCQuadratic | vc_quadratic_square, vc_quadratic_of_square: M/κ ≥ (κr)²/(2π+1), from full-square VCSquare data |
| prop:vc-exp; eq:vc-exp | ProductVC, VCExp | productSelectionVC, vc_exp_square, vc_exp_of_square: M/κ ≥ exp((log 2)κr/2¹⁵)/2, from inner-square VCSquare data |
| cor:vc-subdisks | VCExp | vc_subdisks_of_squares: M ≥ (1/2) sup_B κ_B exp((log 2)κ_B r_B/2¹⁵), with square inputs and restriction monotonicity |
| Appendix A.2, after eq:cross | ThinRectangle | thin_rectangle_mixed_derivatives: C¹ map + continuous density + rectangle identity ⇒ both continuous mixed derivatives |
| eq:C1-stokes; Appendix A introduction | StokesC1Local, StokesPullback | rectangle_stokes_of_contDiffOn_one; rectangle_pullback_stokes: local C¹ on any open neighborhood of an arbitrary closed nondegenerate coordinate rectangle; actual first derivatives, four CCW edge integrals and nested area integral; finite-sum corollary for globally smooth one-form coefficients |

Here θ = 3π/4, cθ = sin θ/θ, C = 2048π and
α = (log 2)√cθ/(8√512) in the constant-curvature estimates.
For variable curvature, r = min(R, 1/L)/8 with r = R/8 if L = 0.
The disk wrappers use finite real peak curvature; infinite peak is immediate
in the paper. See the actual Lean signatures for all positivity, continuity
and indexing hypotheses.

## Explicit geometric inputs (not Lean axioms)

- DiskSquares R M: for every 0 < ℓ < R/2, continuous angle on [0,2ℓ]²
  satisfying the rectangle identity, range (0,π), and sin ω ≥ 1/M.
- VCSquare s κ L M ω ψ H J: continuous data on [0,s]², 0 < ω < π,
  signed rectangle law, |H|, |J| ≤ L and ≤ Lψ/κ² pointwise,
  ψ ≥ (κ²/4) sin ω and sin ω ≥ κ/M. The full-square quadratic estimate
  takes s = 2r; exponential estimate takes s = r/4.
- Subdisk deduction assumes these square data for every eligible subdisk,
  positive finite local peak bounds and their monotonicity under restriction.

The geometric constructions of the characteristic charts and squares,
the Gauss/Codazzi and Gauss–Bonnet derivations of their laws,
the illustrative immersions and the off-path elementary
constant-curvature quadratic comparison are not among the formalized
results. The thin-rectangle theorem assumes the rectangle identity rather
than proving its geometric origin.

## C¹ Stokes scope and the three applications

For P = [a,b] × [c,d], a < b and c < d, the scalar theorem assumes f,g
are C¹ only on an arbitrary open U containing the whole closed rectangle.
It proves the four counterclockwise edge integrals of g df equal
∫_a^b ∫_c^d (g_u f_v − g_v f_u) dv du. The derivatives are actual fderiv
evaluations, including at the boundary. Compact extension, convolution
control of first derivatives and limit passage are proved internally;
there is no approximation, rectangle-law or second-derivative hypothesis.

For α = Σ A_i dx_i on ℝ^m, the finite-sum theorem assumes a local C¹ F
and globally smooth A_i. Its area density is
Σ_i [dA_i(F)(F_u)(F_v)_i − dA_i(F)(F_v)(F_u)_i], exactly F*(dα).
The Stokes proof, approximation and limit helpers add ten named audits,
bringing the standalone total to 50. The author approved the faithfulness
of the two final statements; geometric constructions remain paper work.

- Gauss (A.1): F = (E₁,E₂) and α(a,b) = b·da; this supplies
  ∮ E₂·dE₁ = ∫ Σ_j d(E₂)_j ∧ d(E₁)_j. Frame equations identify the
  density with β₂∧β₁ = −det(S_Y) dA_I in the manuscript.
- Lelieuvre (A.2): each component of ν×dν is a difference of two scalar
  forms. The density is 2ν_u×ν_v. The manuscript's Lelieuvre identities
  identify the boundary term with −2Δ_P X, supplying the rectangle law
  used by thin_rectangle_mixed_derivatives.
- Hazzidakis (A.3), localization caveat: η = dσ/τ is smooth on {τ > 0},
  rather than on all ℝ². Use the scalar local theorem with f = σ,
  g = 1/τ, or smoothly localize the model coefficients near the compact
  chart image. The global-coefficient corollary alone does not directly
  instantiate the unlocalized η. Angle transport and geometric area
  identifications remain manuscript inputs.

These correspondences do not constitute Lean proofs of the three full
geometric applications. DiskSquares and VCSquare remain explicit inputs.

## Provenance

- Source snapshot for all 31 Lean files: development commit
  `dd5622b5c4e786f0d96b12cbdff757bf5d9cd2d3`; statements and proofs are
  copied byte-for-byte. The proof files are unchanged from approved
  Stokes commit `7f89cc11e27f016eb0513efc2a4ad272924e90cd`.
- Earlier square/disk/thin-rectangle review record:
  `d3d7731279144f9b44372cb6303a0c14a847edad`.
- Stokes author approval: December 23, 2026, proof pin `7f89cc1`, recorded
  at `dd5622b5c4e786f0d96b12cbdff757bf5d9cd2d3`.
- QHT-Smooth manuscript HEAD:
  `bff427f7f3d2fffe37e45624ba53a37809b79167`.
- Live manuscript blob reviewed for Stokes:
  `a1492dabdc22d24715007d289a0607ddcfac203b`; SHA-256
  `b37fac79fddac7bedb76a3a417af85b5112efbb09905878fca368247a56664a6`.
- Earlier reviewed mathematical-source SHA-256:
  `5d703253324cd128a0317cbab7a800e952de7bac57c2a1a82953e188f5088cce`.
- Lean: 4.36.0.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- The dependency revisions are unchanged. The standalone manifest retains
  its package name QHTSmoothLean.

The manuscript digest identifies the reviewed source. Source checksums and
standalone and GitHub Actions verification are recorded in SHA256SUMS and
AUDIT-RECEIPT.txt. [GitHub Actions run 51385448033](https://github.com/shankar-cv/QHT-Smooth-Lean/actions/runs/51385448033)
verified the approved source snapshot `e85fa97ac69dd2857c69459bd2afd52a52ea9a8d`:
the full build and all 50 named axiom audits passed with standard axioms
and no sorryAx. Subsequent documentation corrections preserve that Lean
source snapshot. Use the version-specific software DOI and the corresponding
paper reference for archival citation.
