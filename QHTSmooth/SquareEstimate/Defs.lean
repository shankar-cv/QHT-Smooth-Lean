/-
# Definitions for the characteristic square estimate

Source: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex`, §2 (`sec:square`),
Definition `def:identity`, Propositions `thm:square` and `thm:one-sided`.

The definitions `rect`, `incr`, `IsSubrect`, `RectIdentity`, `OneSidedLaw` and `AngleIn` follow the
current paper. The test functions, the weak inequality and the constants below belong to the
compression route, which the paper used at c177b85 and replaced at 34fa01a by endpoint averaging.
Lean keeps that route as an alternate proof. In this directory, a paper label followed by (c177b85)
is cited from that QHT-Smooth commit.

Conventions (deliberate choices, explained in `Notes/SquareEstimate.md`):

* Points of the plane are pairs `p : ℝ × ℝ`; the angle is a function
  `ω : ℝ × ℝ → ℝ`. Lean functions are total, so `ω` has values outside the
  rectangle too; every hypothesis only constrains it *on* the rectangle.
* Integrals over a rectangle are Bochner integrals against Lebesgue measure on
  `ℝ × ℝ` restricted to the closed rectangle.
-/
import Mathlib

open Real MeasureTheory Set

namespace QHTSmooth

/-- The closed axis-parallel rectangle `[u₁,u₂] × [v₁,v₂]`. -/
def rect (u₁ u₂ v₁ v₂ : ℝ) : Set (ℝ × ℝ) := Icc u₁ u₂ ×ˢ Icc v₁ v₂

/-- The increment `Δ_P g = g(u₂,v₂) - g(u₁,v₂) - g(u₂,v₁) + g(u₁,v₁)`
of `g` over `P = [u₁,u₂] × [v₁,v₂]` (Definition `def:identity`). -/
def incr (g : ℝ × ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  g (u₂, v₂) - g (u₁, v₂) - g (u₂, v₁) + g (u₁, v₁)

/-- `[u₁,u₂] × [v₁,v₂]` is a closed axis-parallel subrectangle of `[0,s₁] × [0,s₂]`. -/
def IsSubrect (s₁ s₂ u₁ u₂ v₁ v₂ : ℝ) : Prop :=
  0 ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ s₁ ∧ 0 ≤ v₁ ∧ v₁ ≤ v₂ ∧ v₂ ≤ s₂

/-- The signed rectangle identity `(eq:H)` on `[0,s₁] × [0,s₂]`:
`Δ_P ω = ∫_P sin ω` for every closed subrectangle `P`. -/
def RectIdentity (ω : ℝ × ℝ → ℝ) (s₁ s₂ : ℝ) : Prop :=
  ∀ u₁ u₂ v₁ v₂, IsSubrect s₁ s₂ u₁ u₂ v₁ v₂ →
    incr ω u₁ u₂ v₁ v₂ = ∫ p in rect u₁ u₂ v₁ v₂, sin (ω p)

/-- The one-sided law `(eq:one-sided-law)`: `Δ_P ω ≥ w₀ ∫_P sin ω`
for every closed subrectangle `P` of `[0,s₁] × [0,s₂]`. -/
def OneSidedLaw (ω : ℝ × ℝ → ℝ) (s₁ s₂ w₀ : ℝ) : Prop :=
  ∀ u₁ u₂ v₁ v₂, IsSubrect s₁ s₂ u₁ u₂ v₁ v₂ →
    w₀ * ∫ p in rect u₁ u₂ v₁ v₂, sin (ω p) ≤ incr ω u₁ u₂ v₁ v₂

/-- The angle stays in `[ε, π - ε]` on the closed rectangle `[0,s₁] × [0,s₂]`. -/
def AngleIn (ω : ℝ × ℝ → ℝ) (s₁ s₂ ε : ℝ) : Prop :=
  ∀ p ∈ rect 0 s₁ 0 s₂, ε ≤ ω p ∧ ω p ≤ π - ε

/-! ## Test functions and the weak mixed-derivative inequality

The paper states `∂₁∂₂ f ≥ c f` "in distributions". The proof only ever tests
it against *products* `h₁(x) h₂(y)`, and in Lemma `lem:test` (c177b85) against a
truncated exponential that is Lipschitz but not smooth. We therefore define
the weak inequality directly for products of nonnegative Lipschitz functions
with compact support inside the open interval. For such `h`, `deriv h` is the
almost-everywhere derivative (Rademacher), and `deriv h₁ ⊗ deriv h₂` is the
mixed derivative of `h₁ ⊗ h₂`. -/

/-- `h` is an admissible one-dimensional test on the open interval `(a,b)`:
nonnegative, Lipschitz, and zero outside a closed interval `[a',b'] ⊂ (a,b)`. -/
structure IsTest (h : ℝ → ℝ) (a b : ℝ) : Prop where
  lipschitz : ∃ K, LipschitzWith K h
  nonneg : ∀ x, 0 ≤ h x
  support : ∃ a' b', a < a' ∧ b' < b ∧ ∀ x, x ∉ Icc a' b' → h x = 0

/-- `∂₁∂₂ f ≥ F` weakly on `(0,m₁) × (0,m₂)`, tested against products of
admissible tests:
`∫ F · (h₁ ⊗ h₂) ≤ ∫ f · (h₁' ⊗ h₂')`. -/
def WeakMixedIneq (f F : ℝ × ℝ → ℝ) (m₁ m₂ : ℝ) : Prop :=
  ∀ h₁ h₂ : ℝ → ℝ, IsTest h₁ 0 m₁ → IsTest h₂ 0 m₂ →
    ∫ p in rect 0 m₁ 0 m₂, F p * (h₁ p.1 * h₂ p.2) ≤
      ∫ p in rect 0 m₁ 0 m₂, f p * (deriv h₁ p.1 * deriv h₂ p.2)

/-! ## The constants of `(eq:constants)` (c177b85) -/

/-- `θ = 3π/4`, the common upper angle bound on the selected product set. -/
noncomputable def theta : ℝ := 3 * π / 4

/-- The chord slope `c_θ = sin θ / θ`. -/
noncomputable def cTheta : ℝ := sin theta / theta

/-- `b = 1 - 2/e`. -/
noncomputable def bConst : ℝ := 1 - 2 / exp 1

/-- The factor `max {√e, (2/e)(2/b + 1/(e b²))}` from `(eq:test-bound)` (c177b85). -/
noncomputable def KTest : ℝ :=
  max (sqrt (exp 1)) (2 / exp 1 * (2 / bConst + 1 / (exp 1 * bConst ^ 2)))

/-- `α = √(c_θ/2) / (8 √512)`. -/
noncomputable def alphaConst : ℝ := sqrt (cTheta / 2) / (8 * sqrt 512)

/-- `C = θ · max {√e, (2/e)(2/b + 1/(e b²))}`. -/
noncomputable def CConst : ℝ := theta * KTest

end QHTSmooth
