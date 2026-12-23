# Statement-to-declaration map

This release corresponds to the manuscript mathematical statements reviewed for
faithfulness through December 22, 2026. Subsequent changes to the December 23
master were limited to the abstract and certification/disclosure prose. All declaration names
are in namespace QHTSmooth, under QHTSmooth/SquareEstimate/.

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
the Gauss/Codazzi and Gauss–Bonnet derivations of their laws, the C¹ pullback
Stokes identity, the illustrative immersions and the off-path elementary
constant-curvature quadratic comparison are not among the formalized
results. The thin-rectangle theorem assumes the rectangle identity rather
than proving its geometric origin.

The human statement review is recorded in the development ledger at
the internal source commit below. Source contents were copied without
alterations to theorem statements or proofs.

## Provenance

- Lean development commit: d3d7731279144f9b44372cb6303a0c14a847edad
- Matched manuscript source SHA-256: 5d703253324cd128a0317cbab7a800e952de7bac57c2a1a82953e188f5088cce
- Lean: 4.36.0
- Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842

The manuscript source digest identifies the reviewed mathematical version, not
the final TeX file with the Zenodo reference. The current master was compared
byte-for-byte after removal of the three expository additions made December 23;
the mathematical source is unchanged. The paper identifier will be added to the
release documentation once a preprint is available.
