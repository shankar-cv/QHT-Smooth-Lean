/-
# The chord bound and its weak form

Paper (§2.2 at c177b85): "the chord bound `sin t ≥ c_θ t` for `0 ≤ t ≤ θ = 3π/4`, where
`c_θ = sin θ / θ`", which turns the weak inequality
`∂σ∂τ f ≥ w₀ sin f` into the linear one `∂σ∂τ f ≥ c f`, `c = w₀ c_θ`
(equation `(eq:weak)` (c177b85)). Everything here is proved (no `sorry`).
The weak form belongs to the compression route, kept in Lean as an alternate proof. The chord bound
itself is used in both routes.
-/
import QHTSmooth.SquareEstimate.Increment

open Real MeasureTheory Set

namespace QHTSmooth

lemma theta_pos : 0 < theta := by unfold theta; positivity

lemma theta_lt_pi : theta < π := by unfold theta; linarith [pi_pos]

lemma cTheta_pos : 0 < cTheta :=
  div_pos (sin_pos_of_pos_of_lt_pi theta_pos theta_lt_pi) theta_pos

/-- **Chord bound.** `sin` is concave on `[0, π]`, so its graph lies above the
chord from `(0,0)` to `(θ, sin θ)`. -/
lemma chord_bound {t : ℝ} (ht0 : 0 ≤ t) (htθ : t ≤ theta) : cTheta * t ≤ sin t := by
  have hθ := theta_pos
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have h1 : theta ∈ Icc 0 π := ⟨hθ.le, theta_lt_pi.le⟩
  have ha : 0 ≤ 1 - t / theta := by
    rw [sub_nonneg, div_le_one hθ]; exact htθ
  have hb : 0 ≤ t / theta := div_nonneg ht0 hθ.le
  -- concavity at the convex combination `(1 - t/θ)·0 + (t/θ)·θ = t`
  have key := hconc.2 h0 h1 ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at key
  rw [div_mul_cancel₀ t hθ.ne'] at key
  calc cTheta * t = t / theta * sin theta := by unfold cTheta; ring
    _ ≤ sin t := key

/-! ### Integrability bookkeeping

A paper proof never mentions it, but to compare two integrals Mathlib needs
both integrands to be integrable. Here everything is bounded and measurable
on a rectangle of finite measure. -/

lemma IsTest.continuous {h : ℝ → ℝ} {a b : ℝ} (ht : IsTest h a b) : Continuous h := by
  obtain ⟨K, hK⟩ := ht.lipschitz
  exact hK.continuous

/-- A test function is bounded (it is continuous with compact support). -/
lemma IsTest.bounded {h : ℝ → ℝ} {a b : ℝ} (ht : IsTest h a b) :
    ∃ M, 0 ≤ M ∧ ∀ x, |h x| ≤ M := by
  obtain ⟨a', b', -, -, hz⟩ := ht.support
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := a') (b := b')).exists_bound_of_continuousOn ht.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc a' b'
  · have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [hz x hx, abs_zero]; exact le_max_right _ _

lemma integrableOn_rect_of_bound {F : ℝ × ℝ → ℝ} {u₁ u₂ v₁ v₂ M : ℝ} (hF : Measurable F)
    (hb : ∀ p ∈ rect u₁ u₂ v₁ v₂, |F p| ≤ M) : IntegrableOn F (rect u₁ u₂ v₁ v₂) := by
  refine Measure.integrableOn_of_bounded (M := M) ?_ hF.aestronglyMeasurable ?_
  · exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  · refine ae_restrict_of_forall_mem (measurableSet_rect _ _ _ _) fun p hp => ?_
    rw [Real.norm_eq_abs]; exact hb p hp

/-- **Weak chord step** (`(eq:compressed-sine)` (c177b85) ⟹ `(eq:weak)` (c177b85)).
If `ε ≤ f ≤ θ` on the rectangle and `∂σ∂τ f ≥ w₀ sin f` weakly,
then `∂σ∂τ f ≥ (w₀ c_θ) f` weakly. -/
theorem weak_linear_of_weak_sine {f : ℝ × ℝ → ℝ} {m₁ m₂ w₀ ε : ℝ}
    (hw : 0 < w₀) (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ p ∈ rect 0 m₁ 0 m₂, ε ≤ f p ∧ f p ≤ theta)
    (hW : WeakMixedIneq f (fun p => w₀ * sin (f p)) m₁ m₂) :
    WeakMixedIneq f (fun p => (w₀ * cTheta) * f p) m₁ m₂ := by
  intro h₁ h₂ t₁ t₂
  refine le_trans ?_ (hW h₁ h₂ t₁ t₂)
  obtain ⟨M₁, hM₁, hb₁⟩ := t₁.bounded
  obtain ⟨M₂, hM₂, hb₂⟩ := t₂.bounded
  have hm₁ : Measurable h₁ := t₁.continuous.measurable
  have hm₂ : Measurable h₂ := t₂.continuous.measurable
  have hcθ := cTheta_pos
  -- pointwise size bounds on the rectangle
  have hfabs : ∀ p ∈ rect 0 m₁ 0 m₂, |f p| ≤ theta := fun p hp => by
    obtain ⟨hlo, hhi⟩ := hb p hp
    rw [abs_of_pos (by linarith)]; exact hhi
  have hhh : ∀ p : ℝ × ℝ, |h₁ p.1 * h₂ p.2| ≤ M₁ * M₂ := fun p => by
    rw [abs_mul]; exact mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) hM₁
  apply setIntegral_mono_on
  · -- integrability of the linear side
    refine integrableOn_rect_of_bound (M := w₀ * cTheta * (theta * (M₁ * M₂))) (by fun_prop) ?_
    intro p hp
    have e : |w₀ * cTheta * f p * (h₁ p.1 * h₂ p.2)|
        = (w₀ * cTheta) * (|f p| * |h₁ p.1 * h₂ p.2|) := by
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos hw hcθ)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hfabs p hp) (hhh p) (abs_nonneg _) theta_pos.le) (mul_pos hw hcθ).le
  · -- integrability of the sine side
    refine integrableOn_rect_of_bound (M := w₀ * (M₁ * M₂))
      (by have := Real.continuous_sin.measurable; fun_prop) ?_
    intro p _
    have e : |w₀ * sin (f p) * (h₁ p.1 * h₂ p.2)|
        = w₀ * (|sin (f p)| * |h₁ p.1 * h₂ p.2|) := by
      rw [abs_mul, abs_mul, abs_of_pos hw]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    calc |sin (f p)| * |h₁ p.1 * h₂ p.2| ≤ 1 * (M₁ * M₂) :=
          mul_le_mul (abs_sin_le_one _) (hhh p) (abs_nonneg _) zero_le_one
      _ = M₁ * M₂ := one_mul _
  · exact measurableSet_rect _ _ _ _
  · -- the pointwise comparison is the chord bound
    intro p hp
    obtain ⟨hlo, hhi⟩ := hb p hp
    have hh : 0 ≤ h₁ p.1 * h₂ p.2 := mul_nonneg (t₁.nonneg _) (t₂.nonneg _)
    have hc := chord_bound (by linarith) hhi
    calc w₀ * cTheta * f p * (h₁ p.1 * h₂ p.2)
        = w₀ * (cTheta * f p) * (h₁ p.1 * h₂ p.2) := by ring
      _ ≤ w₀ * sin (f p) * (h₁ p.1 * h₂ p.2) := by gcongr

end QHTSmooth
