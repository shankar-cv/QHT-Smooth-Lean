/-
# The steps of the compression route, as precise statements

Each `def … : Prop` below is the exact Lean statement of one step of the proof the paper gave at
QHT-Smooth c177b85. The paper now uses endpoint averaging instead (34fa01a on); Lean keeps the
compression route as an alternate proof. Lemma `lem:product` is common to both.

This file has *statements only*. The theorems in `Main.lean` are proved **assuming** them (they
appear as explicit hypotheses). All four are proved since session 5: `productSelection`
(`Product.lean`), `compression_proof` (`Compression.lean`), `rescale` (`Rescale.lean`) and
`testIntegral` (`TestFn.lean`). `Open.lean` combines them into the unconditional theorems.

None of these is a background fact from the literature: they are steps of the argument itself
(see `Notes/SquareEstimate.md` §5, §9).
-/
import QHTSmooth.SquareEstimate.Endgame

open Real MeasureTheory Set

namespace QHTSmooth

/-- **The selected product for `thm:one-sided`** (a product with a common upper angle bound).
At QHT-Smooth facee23 this is the first paragraph of the proof of `thm:one-sided`, which applies
the general `lem:product` (`productSelection_of_incr_ge`, `Product.lean`) with `η = 0`, `N = 8`;
at c177b85 it was `lem:product` itself.

From the hypotheses of Proposition `thm:one-sided`, produce compact sets
`S₁ ⊆ [0,s₁]`, `S₂ ⊆ [0,s₂]` with `|S₁| ≥ s₁/64`, `|S₂| ≥ s₂/8`, and an angle
`g` (either `ω` or its reflected supplement) satisfying the same hypotheses
with `g ≤ θ` on `S₁ × S₂`. -/
def ProductSelectionStmt : Prop :=
  ∀ (s₁ s₂ w₀ ε : ℝ) (ω : ℝ × ℝ → ℝ),
    0 < s₁ → 0 < s₂ → 0 < w₀ → 0 < ε → ε ≤ π / 2 →
    ContinuousOn ω (rect 0 s₁ 0 s₂) → AngleIn ω s₁ s₂ ε → OneSidedLaw ω s₁ s₂ w₀ →
    ∃ (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ),
      ContinuousOn g (rect 0 s₁ 0 s₂) ∧ AngleIn g s₁ s₂ ε ∧ OneSidedLaw g s₁ s₂ w₀ ∧
      IsCompact S₁ ∧ IsCompact S₂ ∧ S₁ ⊆ Icc 0 s₁ ∧ S₂ ⊆ Icc 0 s₂ ∧
      s₁ / 64 ≤ (volume S₁).toReal ∧ s₂ / 8 ≤ (volume S₂).toReal ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, g (u, v) ≤ theta

/-- **Cumulative coordinates, `(eq:compressed-sine)` (c177b85).** For the selected
`g, S₁, S₂`, the compressed angle `f(σ,τ) = g(q₁ σ, q₂ τ)` on
`(0,|S₁|) × (0,|S₂|)` takes values in `[ε, θ]` and satisfies
`∂σ∂τ f ≥ w₀ sin f` weakly (against product tests). -/
def CompressionStmt : Prop :=
  ∀ (s₁ s₂ w₀ ε : ℝ) (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ),
    0 < s₁ → 0 < s₂ → 0 < w₀ → 0 < ε → ε ≤ π / 2 →
    ContinuousOn g (rect 0 s₁ 0 s₂) → AngleIn g s₁ s₂ ε → OneSidedLaw g s₁ s₂ w₀ →
    IsCompact S₁ → IsCompact S₂ → S₁ ⊆ Icc 0 s₁ → S₂ ⊆ Icc 0 s₂ →
    0 < (volume S₁).toReal → 0 < (volume S₂).toReal →
    (∀ u ∈ S₁, ∀ v ∈ S₂, g (u, v) ≤ theta) →
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧
      (∀ p ∈ rect 0 (volume S₁).toReal 0 (volume S₂).toReal, ε ≤ f p ∧ f p ≤ theta) ∧
      WeakMixedIneq f (fun p => w₀ * sin (f p)) (volume S₁).toReal (volume S₂).toReal

/-- **Reciprocal rescaling to a square** (first sentence of the proof of the
rectangle and square estimates). `(σ,τ) ↦ (λσ, τ/λ)` has unit Jacobian and
preserves the weak inequality `∂₁∂₂ f ≥ c f`; it maps `(0,m₁) × (0,m₂)` onto
a square of side `√(m₁ m₂)`. -/
def RescaleStmt : Prop :=
  ∀ (m₁ m₂ c ε θ' : ℝ) (f : ℝ × ℝ → ℝ),
    0 < m₁ → 0 < m₂ → Measurable f →
    (∀ p ∈ rect 0 m₁ 0 m₂, ε ≤ f p ∧ f p ≤ θ') →
    WeakMixedIneq f (fun p => c * f p) m₁ m₂ →
    ∃ f' : ℝ × ℝ → ℝ, Measurable f' ∧
      (∀ p ∈ rect 0 (sqrt (m₁ * m₂)) 0 (sqrt (m₁ * m₂)), ε ≤ f' p ∧ f' p ≤ θ') ∧
      WeakMixedIneq f' (fun p => c * f' p) (sqrt (m₁ * m₂)) (sqrt (m₁ * m₂))

/-- **Integral half of Lemma `lem:test` (c177b85).** Testing `∂₁∂₂ f ≥ c f` on a square
of side `d` with `h ⊗ h`, `h(x) = (e^{-a|x - d/2|} - E)₊`, `a = √(c/2)`,
`ℓ = d/4`, `r = aℓ`, `E = e^{-r}`, and `H = ∫ h = 2a⁻¹(1 - (1+r)e^{-r})`,
gives `ε H² ≤ θ' (4ℓEH + 4ℓ²E²)`.
(The hypothesis `0 < ε`, i.e. `f > 0`, is used when bounding
`f h'h' ≤ f a²(h+E)²`; the paper has it from `0 < ε ≤ f`.) -/
def TestIntegralStmt : Prop :=
  ∀ (d c ε θ' : ℝ) (f : ℝ × ℝ → ℝ),
    0 < d → 0 < c → 0 < ε → Measurable f →
    (∀ p ∈ rect 0 d 0 d, ε ≤ f p ∧ f p ≤ θ') →
    WeakMixedIneq f (fun p => c * f p) d d →
    ∀ a ℓ : ℝ, a = sqrt (c / 2) → ℓ = d / 4 →
      ε * (2 / a * (1 - (1 + a * ℓ) * exp (-(a * ℓ)))) ^ 2 ≤
        θ' * (4 * ℓ * exp (-(a * ℓ)) * (2 / a * (1 - (1 + a * ℓ) * exp (-(a * ℓ))))
          + 4 * ℓ ^ 2 * exp (-(a * ℓ)) ^ 2)

end QHTSmooth
