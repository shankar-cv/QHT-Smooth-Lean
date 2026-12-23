/-
# Algebra of rectangle increments

Elementary facts about `incr` used in Lemma `lem:product` of the paper:
additivity, nonnegativity under the one-sided law, and the edge-trace
decomposition `ω = F₁ + F₂ + R` with `-η ≤ R ≤ (increment of the strip) + 2η`
when every increment is at least `-η`.
Everything here is proved (no `sorry`).
-/
import QHTSmooth.SquareEstimate.Defs

open Real MeasureTheory Set

namespace QHTSmooth

variable {ω : ℝ × ℝ → ℝ}

lemma measurableSet_rect (u₁ u₂ v₁ v₂ : ℝ) : MeasurableSet (rect u₁ u₂ v₁ v₂) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Increments add over two rectangles side by side in `u`. -/
lemma incr_add_u (g : ℝ × ℝ → ℝ) (u₁ u₂ u₃ v₁ v₂ : ℝ) :
    incr g u₁ u₂ v₁ v₂ + incr g u₂ u₃ v₁ v₂ = incr g u₁ u₃ v₁ v₂ := by
  unfold incr; ring

/-- Increments add over two rectangles stacked in `v`. -/
lemma incr_add_v (g : ℝ × ℝ → ℝ) (u₁ u₂ v₁ v₂ v₃ : ℝ) :
    incr g u₁ u₂ v₁ v₂ + incr g u₁ u₂ v₂ v₃ = incr g u₁ u₂ v₁ v₃ := by
  unfold incr; ring

/-- The signed rectangle identity `(eq:H)` is the one-sided law with `w₀ = 1`. -/
lemma oneSidedLaw_of_rectIdentity {s₁ s₂ : ℝ} (h : RectIdentity ω s₁ s₂) :
    OneSidedLaw ω s₁ s₂ 1 := by
  intro u₁ u₂ v₁ v₂ hP
  rw [one_mul, h u₁ u₂ v₁ v₂ hP]

/-- A subrectangle lies inside the big rectangle. -/
lemma IsSubrect.subset {s₁ s₂ u₁ u₂ v₁ v₂ : ℝ} (hP : IsSubrect s₁ s₂ u₁ u₂ v₁ v₂) :
    rect u₁ u₂ v₁ v₂ ⊆ rect 0 s₁ 0 s₂ := by
  obtain ⟨h1, -, h3, h4, -, h6⟩ := hP
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- If the angle lies in `[ε, π - ε]` with `ε ≥ 0`, then `∫_P sin ω ≥ 0`. -/
lemma integral_sin_nonneg {s₁ s₂ ε u₁ u₂ v₁ v₂ : ℝ} (hA : AngleIn ω s₁ s₂ ε) (hε : 0 ≤ ε)
    (hP : IsSubrect s₁ s₂ u₁ u₂ v₁ v₂) :
    0 ≤ ∫ p in rect u₁ u₂ v₁ v₂, sin (ω p) := by
  apply setIntegral_nonneg (measurableSet_rect _ _ _ _)
  intro p hp
  obtain ⟨hlo, hhi⟩ := hA p (hP.subset hp)
  exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- Under the one-sided law (with `w₀ ≥ 0`) every increment is nonnegative. -/
lemma incr_nonneg {s₁ s₂ w₀ ε u₁ u₂ v₁ v₂ : ℝ} (hlaw : OneSidedLaw ω s₁ s₂ w₀)
    (hw : 0 ≤ w₀) (hA : AngleIn ω s₁ s₂ ε) (hε : 0 ≤ ε)
    (hP : IsSubrect s₁ s₂ u₁ u₂ v₁ v₂) : 0 ≤ incr ω u₁ u₂ v₁ v₂ :=
  (mul_nonneg hw (integral_sin_nonneg hA hε hP)).trans (hlaw u₁ u₂ v₁ v₂ hP)

/-- On the full rectangle the increment is at most `2π` (paper: "The full
rectangle has increment at most `2π`"). In fact it is at most `2π - 4ε`. -/
lemma incr_le_two_pi {s₁ s₂ ε : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hA : AngleIn ω s₁ s₂ ε)
    (hε : 0 ≤ ε) : incr ω 0 s₁ 0 s₂ ≤ 2 * π := by
  have mem : ∀ u v, 0 ≤ u → u ≤ s₁ → 0 ≤ v → v ≤ s₂ → ((u, v) : ℝ × ℝ) ∈ rect 0 s₁ 0 s₂ :=
    fun u v h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have a := hA _ (mem s₁ s₂ hs₁ le_rfl hs₂ le_rfl)
  have b := hA _ (mem 0 s₂ le_rfl hs₁ hs₂ le_rfl)
  have c := hA _ (mem s₁ 0 hs₁ le_rfl le_rfl hs₂)
  have d := hA _ (mem 0 0 le_rfl hs₁ le_rfl hs₂)
  unfold incr
  linarith

/-- **Edge-trace decomposition** (proof of Lemma `lem:product`).
In coordinates with lower-left corner `(u₀, 0)`,
`ω(u,v) = F₁(u) + F₂(v) + R(u,v)` where `F₁(u) = ω(u,0)`,
`F₂(v) = ω(u₀,v) - ω(u₀,0)` and `R(u,v) = Δ_{[u₀,u]×[0,v]} ω`. -/
lemma edge_decomposition (u₀ u v : ℝ) :
    ω (u, v) = ω (u, 0) + (ω (u₀, v) - ω (u₀, 0)) + incr ω u₀ u 0 v := by
  unfold incr; ring

/-- **The remainder is controlled by the strip's increment** (proof of Lemma `lem:product`): if every
increment is at least `-η`, then for `(u,v)` in the strip `[u₀,u₁] × [0,s₂]`,
`-η ≤ Δ_{[u₀,u]×[0,v]} ω ≤ Δ_{[u₀,u₁]×[0,s₂]} ω + 2η`. -/
lemma remainder_bounds_of_incr_ge {s₁ s₂ η u₀ u₁ u v : ℝ}
    (hincr : ∀ u₁ u₂ v₁ v₂, IsSubrect s₁ s₂ u₁ u₂ v₁ v₂ → -η ≤ incr ω u₁ u₂ v₁ v₂)
    (h0 : 0 ≤ u₀) (hu₀ : u₀ ≤ u) (hu₁ : u ≤ u₁) (hs : u₁ ≤ s₁)
    (hv0 : 0 ≤ v) (hv : v ≤ s₂) :
    -η ≤ incr ω u₀ u 0 v ∧ incr ω u₀ u 0 v ≤ incr ω u₀ u₁ 0 s₂ + 2 * η := by
  -- The strip splits into three subrectangles: the corner rectangle, the
  -- rectangle to its right, and the rectangle above both.
  have hR := hincr u₀ u 0 v ⟨h0, hu₀, hu₁.trans hs, le_rfl, hv0, hv⟩
  have hRight := hincr u u₁ 0 v ⟨h0.trans hu₀, hu₁, hs, le_rfl, hv0, hv⟩
  have hTop := hincr u₀ u₁ v s₂ ⟨h0, hu₀.trans hu₁, hs, hv0, hv, le_rfl⟩
  have split : incr ω u₀ u₁ 0 s₂ = incr ω u₀ u 0 v + incr ω u u₁ 0 v + incr ω u₀ u₁ v s₂ := by
    unfold incr; ring
  exact ⟨hR, by linarith⟩

end QHTSmooth
