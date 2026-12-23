/-
# The signed boundary flux and the rectangle law with flux

Source: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at 1ec3eb3, §2, equations
`(eq:vc-flux)` and `(eq:endpoint-law)`. Statements approved by Shankar on
2026-12-18 (`Notes/SquareEstimate.md` §17); frozen.
-/
import QHTSmooth.SquareEstimate.Defs

open Real MeasureTheory Set

namespace QHTSmooth

/-- The signed flux `(eq:vc-flux)` of `(H, J)` through the boundary of
`[u₁,u₂] × [v₁,v₂]`:
`∫ [H(u₂,v) - H(u₁,v)] dv + ∫ [J(u,v₂) - J(u,v₁)] du`. -/
noncomputable def flux (H J : ℝ × ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  (∫ v in v₁..v₂, (H (u₂, v) - H (u₁, v))) + ∫ u in u₁..u₂, (J (u, v₂) - J (u, v₁))

/-- The rectangle law with flux `(eq:endpoint-law)`: `Δ_P g ≥ ∫_P ρ + 𝓕(P)`
for every closed subrectangle `P` of `[0,s₁] × [0,s₂]`. -/
def FluxLaw (g ρ H J : ℝ × ℝ → ℝ) (s₁ s₂ : ℝ) : Prop :=
  ∀ u₁ u₂ v₁ v₂, IsSubrect s₁ s₂ u₁ u₂ v₁ v₂ →
    (∫ p in rect u₁ u₂ v₁ v₂, ρ p) + flux H J u₁ u₂ v₁ v₂ ≤ incr g u₁ u₂ v₁ v₂

end QHTSmooth
