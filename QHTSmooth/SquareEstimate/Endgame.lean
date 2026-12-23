/-
# The scalar endgame of the exponential test, and the constants

Paper: the last half of the proof of Lemma `lem:test` (c177b85) (from
`(c - a²) ε H² ≤ a² θ (4ℓEH + 4ℓ²E²)` to `(eq:test-bound)` (c177b85)), and the
comparison of exponents in the proof of Propositions `thm:one-sided`,
`thm:square` (`(eq:constants)` (c177b85)). Pure real-number inequalities; everything
here is proved (no `sorry`).

Alternate route: the paper replaced this argument by endpoint averaging at 34fa01a; Lean keeps it.
-/
import QHTSmooth.SquareEstimate.Chord

open Real

namespace QHTSmooth

lemma exp_one_gt_two : (2 : ℝ) < exp 1 := by
  have := Real.exp_one_gt_d9; linarith

lemma bConst_pos : 0 < bConst := by
  unfold bConst
  have h := exp_one_gt_two
  have : 2 / exp 1 < 1 := by rw [div_lt_one (by linarith)]; exact h
  linarith

lemma KTest_pos : 0 < KTest :=
  lt_of_lt_of_le (sqrt_pos.2 (exp_pos 1)) (le_max_left _ _)

/-- The workhorse: `x ≤ e^{x-1}` for all real `x` (tangent line of `exp` at 1). -/
lemma le_exp_sub_one (x : ℝ) : x ≤ exp (x - 1) := by
  have := Real.add_one_le_exp (x - 1); linarith

/-- `r e^{-r} ≤ e^{-1}`. -/
lemma mul_exp_neg_le (r : ℝ) : r * exp (-r) ≤ exp (-1) := by
  calc r * exp (-r) ≤ exp (r - 1) * exp (-r) :=
        mul_le_mul_of_nonneg_right (le_exp_sub_one r) (exp_pos _).le
    _ = exp (-1) := by rw [← exp_add]; ring_nf

/-- `r e^{-r/2} ≤ 2 e^{-1}`. -/
lemma mul_exp_neg_half_le (r : ℝ) : r * exp (-r / 2) ≤ 2 * exp (-1) := by
  have h := le_exp_sub_one (r / 2)
  calc r * exp (-r / 2) ≤ (2 * exp (r / 2 - 1)) * exp (-r / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = 2 * exp (-1) := by rw [mul_assoc, ← exp_add]; ring_nf

/-- For `r ≥ 1`: `(1 + r) e^{-r} ≤ 2 e^{-1}`, so the denominator
`1 - (1+r)e^{-r}` is at least `b = 1 - 2/e`. -/
lemma denom_ge_b {r : ℝ} (hr : 1 ≤ r) : bConst ≤ 1 - (1 + r) * exp (-r) := by
  have h := le_exp_sub_one r
  have key : (1 + r) * exp (-r) ≤ 2 * exp (-1) :=
    calc (1 + r) * exp (-r) ≤ (2 * exp (r - 1)) * exp (-r) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = 2 * exp (-1) := by rw [mul_assoc, ← exp_add]; ring_nf
  have h2e : 2 / exp 1 = 2 * exp (-1) := by rw [Real.exp_neg, div_eq_mul_inv]
  unfold bConst
  linarith

/-- For `r > 0` the denominator is positive: `(1 + r) e^{-r} < 1`. -/
lemma denom_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - (1 + r) * exp (-r) := by
  have h : r + 1 < exp r := Real.add_one_lt_exp hr.ne'
  have : (1 + r) * exp (-r) < exp r * exp (-r) :=
    mul_lt_mul_of_pos_right (by linarith) (exp_pos _)
  rw [← exp_add, add_neg_cancel, exp_zero] at this
  linarith

/-- **Endgame of Lemma `lem:test` (c177b85).** If `ε ≤ θ'` and `ε ≤ θ' (2z + z²)` with
`z = r e^{-r} / (1 - (1+r) e^{-r})`, then `ε ≤ θ' K e^{-r/2}`. -/
theorem test_endgame {ε θ' r z : ℝ} (hθ : 0 ≤ θ') (hr : 0 < r) (h1 : ε ≤ θ')
    (h2 : ε ≤ θ' * (2 * z + z ^ 2))
    (hz : z = r * exp (-r) / (1 - (1 + r) * exp (-r))) :
    ε ≤ θ' * KTest * exp (-r / 2) := by
  rcases lt_or_ge r 1 with hr1 | hr1
  · -- Case `0 < r < 1`: use the trivial bound `ε ≤ θ'` and `1 ≤ √e e^{-r/2}`.
    have hsq : sqrt (exp 1) = exp (1 / 2) := by
      rw [show (1 : ℝ) / 2 = 1 / 2 by rfl, ← Real.exp_half]
    have hge : 1 ≤ sqrt (exp 1) * exp (-r / 2) := by
      rw [hsq, ← exp_add]; exact Real.one_le_exp (by linarith)
    calc ε ≤ θ' := h1
      _ ≤ θ' * (sqrt (exp 1) * exp (-r / 2)) := le_mul_of_one_le_right hθ hge
      _ ≤ θ' * (KTest * exp (-r / 2)) := by
          gcongr; exact le_max_left _ _
      _ = θ' * KTest * exp (-r / 2) := by ring
  · -- Case `r ≥ 1`.
    have hb := bConst_pos
    have hD := denom_ge_b hr1
    have hD0 : 0 < 1 - (1 + r) * exp (-r) := lt_of_lt_of_le hb hD
    set E := exp (-r) with hE
    set D := 1 - (1 + r) * E with hDdef
    set e1 := exp (-1) with he1
    have hrE : 0 ≤ r * E := mul_nonneg (by linarith) (exp_pos _).le
    -- z ≤ rE/b and z ≤ e⁻¹/b
    have hz0 : 0 ≤ z := by rw [hz]; exact div_nonneg hrE hD0.le
    have hz1 : z ≤ r * E / bConst := by
      rw [hz]; exact div_le_div_of_nonneg_left hrE hb hD
    have hz2 : z ≤ e1 / bConst :=
      hz1.trans (div_le_div_of_nonneg_right (mul_exp_neg_le r) hb.le)
    -- 2z + z² ≤ rE (2/b + e⁻¹/b²)
    have hpoly : 2 * z + z ^ 2 ≤ r * E * (2 / bConst + e1 / bConst ^ 2) := by
      have : z ^ 2 ≤ (r * E / bConst) * (e1 / bConst) := by
        rw [sq]; exact mul_le_mul hz1 hz2 hz0 (div_nonneg hrE hb.le)
      have : r * E * (2 / bConst + e1 / bConst ^ 2)
          = 2 * (r * E / bConst) + (r * E / bConst) * (e1 / bConst) := by
        field_simp
      linarith
    -- rE = (r e^{-r/2}) e^{-r/2} ≤ 2e⁻¹ e^{-r/2}
    have hrE' : r * E ≤ 2 * e1 * exp (-r / 2) := by
      have : r * E = (r * exp (-r / 2)) * exp (-r / 2) := by
        rw [hE, mul_assoc, ← exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_exp_neg_half_le r) (exp_pos _).le
    have hcoef : 0 ≤ 2 / bConst + e1 / bConst ^ 2 := by positivity
    -- identify the second entry of the max in `KTest`
    have hK : 2 * e1 * (2 / bConst + e1 / bConst ^ 2) ≤ KTest := by
      have : 2 * e1 * (2 / bConst + e1 / bConst ^ 2)
          = 2 / exp 1 * (2 / bConst + 1 / (exp 1 * bConst ^ 2)) := by
        rw [he1, Real.exp_neg]; field_simp
      rw [this]; exact le_max_right _ _
    calc ε ≤ θ' * (2 * z + z ^ 2) := h2
      _ ≤ θ' * (r * E * (2 / bConst + e1 / bConst ^ 2)) := by gcongr
      _ ≤ θ' * (2 * e1 * exp (-r / 2) * (2 / bConst + e1 / bConst ^ 2)) := by gcongr
      _ = θ' * (2 * e1 * (2 / bConst + e1 / bConst ^ 2)) * exp (-r / 2) := by ring
      _ ≤ θ' * KTest * exp (-r / 2) := by gcongr

/-- **Algebraic middle step of Lemma `lem:test` (c177b85).** With `c = 2a²`, the
inequality `ε H² ≤ θ' (4ℓEH + 4ℓ²E²)`, where `H = ∫ h = 2a⁻¹(1 - (1+r)e^{-r})`,
says `ε ≤ θ'(2z + z²)` with `z = 2ℓE/H = r e^{-r}/(1 - (1+r)e^{-r})`. Combined
with the endgame this gives `(eq:test-bound)` (c177b85). -/
theorem test_bound_of_integral_ineq {ε θ' a ℓ : ℝ} (hθ : 0 ≤ θ') (ha : 0 < a) (hℓ : 0 < ℓ)
    (h1 : ε ≤ θ')
    (hI : ε * (2 / a * (1 - (1 + a * ℓ) * exp (-(a * ℓ)))) ^ 2 ≤
      θ' * (4 * ℓ * exp (-(a * ℓ)) * (2 / a * (1 - (1 + a * ℓ) * exp (-(a * ℓ))))
        + 4 * ℓ ^ 2 * exp (-(a * ℓ)) ^ 2)) :
    ε ≤ θ' * KTest * exp (-(a * ℓ) / 2) := by
  have hr : 0 < a * ℓ := mul_pos ha hℓ
  have hD := denom_pos hr
  set r := a * ℓ with hrdef
  set E := exp (-r)
  set D := 1 - (1 + r) * E with hDdef
  set z := r * E / D with hzdef
  have hH : 0 < 2 / a * D := mul_pos (div_pos two_pos ha) hD
  refine test_endgame hθ hr h1 ?_ hzdef
  -- divide `hI` by `H²`: `4ℓEH / H² = 2z` and `4ℓ²E² / H² = z²`
  have hz' : z = 2 * ℓ * E / (2 / a * D) := by
    rw [hzdef, hrdef]; field_simp
  have key : θ' * (2 * z + z ^ 2) * (2 / a * D) ^ 2 =
      θ' * (4 * ℓ * E * (2 / a * D) + 4 * ℓ ^ 2 * E ^ 2) := by
    rw [hz']; field_simp; ring
  rw [← key] at hI
  exact le_of_mul_le_mul_right hI (pow_pos hH 2)

/-- **Comparison of exponents** (proof of Proposition `thm:one-sided`).
With `c = w₀ c_θ`, `a = √(c/2)`, `d = √(m₁ m₂)`, `r = a d / 4`, and
`m₁ ≥ s₁/64`, `m₂ ≥ s₂/8`, one has `r/2 ≥ α √(w₀ s₁ s₂)`. -/
theorem exponent_bound {s₁ s₂ w₀ m₁ m₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hw : 0 < w₀)
    (hm₁ : s₁ / 64 ≤ m₁) (hm₂ : s₂ / 8 ≤ m₂) :
    alphaConst * sqrt (w₀ * s₁ * s₂) ≤
      sqrt (w₀ * cTheta / 2) * (sqrt (m₁ * m₂) / 4) / 2 := by
  have hc := cTheta_pos
  -- `positivity` cannot use hypotheses such as `0 < s₁`, so record the facts first.
  have hm₁p : 0 < m₁ := lt_of_lt_of_le (div_pos hs₁ (by norm_num)) hm₁
  have hm₂p : 0 < m₂ := lt_of_lt_of_le (div_pos hs₂ (by norm_num)) hm₂
  have hwss : 0 ≤ w₀ * s₁ * s₂ := (mul_pos (mul_pos hw hs₁) hs₂).le
  have hmm : 0 ≤ m₁ * m₂ := (mul_pos hm₁p hm₂p).le
  have hc2 : 0 ≤ cTheta / 2 := (div_pos hc two_pos).le
  have hwc : 0 ≤ w₀ * cTheta / 2 := (div_pos (mul_pos hw hc) two_pos).le
  have hX : 0 ≤ alphaConst * sqrt (w₀ * s₁ * s₂) := by unfold alphaConst; positivity
  have hY : 0 ≤ sqrt (w₀ * cTheta / 2) * (sqrt (m₁ * m₂) / 4) / 2 := by positivity
  -- compare squares
  rw [← abs_of_nonneg hX, ← abs_of_nonneg hY, ← sq_le_sq]
  have hm : s₁ / 64 * (s₂ / 8) ≤ m₁ * m₂ :=
    mul_le_mul hm₁ hm₂ (div_pos hs₂ (by norm_num)).le hm₁p.le
  have e1 : (alphaConst * sqrt (w₀ * s₁ * s₂)) ^ 2
      = cTheta / 2 / (64 * 512) * (w₀ * s₁ * s₂) := by
    unfold alphaConst
    rw [mul_pow, div_pow, mul_pow, sq_sqrt hc2, sq_sqrt hwss, sq_sqrt (by norm_num)]
    ring
  have e2 : (sqrt (w₀ * cTheta / 2) * (sqrt (m₁ * m₂) / 4) / 2) ^ 2
      = w₀ * cTheta / 2 * (m₁ * m₂) / 64 := by
    rw [div_pow, mul_pow, div_pow, sq_sqrt hwc, sq_sqrt hmm]
    ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hm hwc]

end QHTSmooth
