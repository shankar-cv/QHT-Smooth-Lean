/-
# The quadratic bound in variable curvature (P-16)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at ec43894, §4, `(eq:vc-quadratic)`.
Both theorem statements approved by Shankar in session 14 (2026-12-20).
The geometric input is the existing named hypothesis `VCSquare` on the full square
of side `2 * r`, translated from `[-r,r]²` to `[0,2r]²`.
-/
import QHTSmooth.SquareEstimate.VCExp

open Real MeasureTheory Set

namespace QHTSmooth

/-- The variable-curvature quadratic estimate, conditional on `VCSquare` on the full square. -/
theorem vc_quadratic_square
    {r κ L M : ℝ} {ω ψ H J : ℝ × ℝ → ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hM : 0 < M) (hLr : 8 * L * r ≤ 1)
    (hQ : VCSquare (2 * r) κ L M ω ψ H J) :
    (κ * r) ^ 2 / (2 * π + 1) ≤ M / κ := by
  have hs : 0 ≤ 2 * r := by positivity
  have hlow : κ ^ 3 * r ^ 2 / M ≤ ∫ p in rect 0 (2 * r) 0 (2 * r), ψ p := by
    calc
      κ ^ 3 * r ^ 2 / M = (2 * r - 0) * (2 * r - 0) * (κ ^ 3 / (4 * M)) := by
        field_simp
        ring
      _ ≤ _ := by
        refine mul_area_le_integral hs hs hQ.integrableOn fun p hp => ?_
        calc
          κ ^ 3 / (4 * M) = κ ^ 2 / 4 * (κ / M) := by field_simp
          _ ≤ κ ^ 2 / 4 * sin (ω p) :=
            mul_le_mul_of_nonneg_left (hQ.sin_lower p hp) (by positivity)
          _ ≤ ψ p := hQ.density p hp
  have hupp : ∫ p in rect 0 (2 * r) 0 (2 * r), ψ p ≤ 2 * π + 1 := by
    linarith [hQ.integral_le_perimeter hs hL]
  have hmass := (div_le_iff₀ hM).mp (hlow.trans hupp)
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * π + 1) hκ]
  nlinarith only [hmass]

/-- The quadratic estimate at the paper's radius `vcScale R L`, conditional on `VCSquare`. -/
theorem vc_quadratic_of_square
    {R κ L M : ℝ}
    (hR : 0 < R) (hκ : 0 < κ)
    (hL : 0 ≤ L) (hM : 0 < M)
    (hQ : ∃ ω ψ H J,
      VCSquare (2 * vcScale R L) κ L M ω ψ H J) :
    (κ * vcScale R L) ^ 2 / (2 * π + 1) ≤ M / κ := by
  obtain ⟨ω, ψ, H, J, hQ⟩ := hQ
  exact vc_quadratic_square (vcScale_pos hR hL) hκ hL hM (mul_vcScale_le R hL) hQ

end QHTSmooth
