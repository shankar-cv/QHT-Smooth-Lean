/-
# The truncated exponential test (`TestIntegralStmt`, Lemma `lem:test` (c177b85), integral half)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex`, Lemma `lem:test` (c177b85). With
`a = √(c/2)`, `ℓ = d/4`, `E = e^{−aℓ}`, the test is
`h(x) = (e^{−a|x−d/2|} − E)₊`, supported in `I = [d/4, 3d/4]`.

1. **Admissible.** `h` is nonnegative, `a`-Lipschitz, and zero off `I`
   (`isTest_truncExp`).
2. **Derivative.** `|h'| ≤ a k` *everywhere*, with `k = h + E·1_I`
   (`abs_deriv_truncExp_le`). Lean's `deriv` is `0` where `h` is not
   differentiable; where it is, `h'` equals the right derivative, which is
   `±a(h + E)` on `I` and `0` off it. So no a.e. argument is needed.
3. **Integrals.** `∫₀^d h = H := 2a⁻¹(1 − (1+aℓ)E)` (`integral_truncExp`),
   `∫₀^d k = H + 2ℓE`, and Fubini gives `∫ h⊗h = H²`, `∫ k⊗k = (H+2ℓE)²`.
4. **Assembly.** With `J = ∫ f·h⊗h`:
   `cεH² ≤ cJ ≤ ∫ f·h'⊗h' ≤ a²∫ f·k⊗k ≤ a²(J + θ'((H+2ℓE)² − H²))`,
   and `a² = c/2` gives `εH² ≤ J ≤ θ'(4ℓEH + 4ℓ²E²)`. The bound
   `f·h'⊗h' ≤ f·a²k⊗k` uses `f ≥ 0`, i.e. `0 < ε` (note §6.2).

Alternate route: the paper replaced this argument by endpoint averaging at 34fa01a; Lean keeps it.
-/
import QHTSmooth.SquareEstimate.Steps
import QHTSmooth.SquareEstimate.Chord

open Real MeasureTheory Set Filter Topology

namespace QHTSmooth

/-- The truncated exponential test `h(x) = (e^{−a|x−d/2|} − e^{−a d/4})₊` of Lemma
`lem:test` (c177b85). -/
noncomputable def truncExp (a d x : ℝ) : ℝ :=
  max (exp (-(a * |x - d / 2|)) - exp (-(a * (d / 4)))) 0

/-- The majorant `k = h + E·1_{[d/4,3d/4]}`, with `|h'| ≤ a k`. -/
noncomputable def truncExpMaj (a d x : ℝ) : ℝ :=
  truncExp a d x + (Icc (d / 4) (3 * d / 4)).indicator (fun _ => exp (-(a * (d / 4)))) x

/-! ## Pointwise facts -/

/-- `t ↦ e^{−at}` is `a`-Lipschitz on `[0,∞)`, from `1 − e^{−v} ≤ v`. -/
lemma abs_exp_neg_sub_le {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |exp (-(a * s)) - exp (-(a * t))| ≤ a * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this ht hs (not_le.mp hst).le
  have h1 : exp (-(a * t)) = exp (-(a * s)) * exp (-(a * (t - s))) := by
    rw [← exp_add]; ring_nf
  have h2 : -(a * (t - s)) + 1 ≤ exp (-(a * (t - s))) := add_one_le_exp _
  have h3 : exp (-(a * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h4 : 0 < exp (-(a * s)) := exp_pos _
  have h5 : exp (-(a * t)) ≤ exp (-(a * s)) := exp_le_exp.mpr (by nlinarith)
  have h6 : 0 ≤ a * (t - s) := mul_nonneg ha (sub_nonneg.mpr hst)
  rw [abs_of_nonneg (sub_nonneg.mpr h5), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le, mul_le_mul_of_nonneg_right h3 h6]

lemma truncExp_nonneg (a d x : ℝ) : 0 ≤ truncExp a d x := le_max_right _ _

lemma truncExp_eq_zero {a d x : ℝ} (ha : 0 ≤ a) (hx : d / 4 ≤ |x - d / 2|) :
    truncExp a d x = 0 := by
  refine max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr ?_))
  exact neg_le_neg (mul_le_mul_of_nonneg_left hx ha)

lemma truncExp_eq_of_le {a d x : ℝ} (ha : 0 ≤ a) (hx : |x - d / 2| ≤ d / 4) :
    truncExp a d x = exp (-(a * |x - d / 2|)) - exp (-(a * (d / 4))) := by
  refine max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr ?_))
  exact neg_le_neg (mul_le_mul_of_nonneg_left hx ha)

lemma truncExp_le_one {a d : ℝ} (ha : 0 ≤ a) (x : ℝ) : truncExp a d x ≤ 1 := by
  have h1 : exp (-(a * |x - d / 2|)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (abs_nonneg _)))
  have h2 := exp_pos (-(a * (d / 4)))
  exact max_le (by linarith) zero_le_one

lemma lipschitzWith_truncExp {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    LipschitzWith (Real.toNNReal a) (truncExp a d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ ha]
  unfold truncExp
  calc |max (exp (-(a * |x - d / 2|)) - exp (-(a * (d / 4)))) 0
        - max (exp (-(a * |y - d / 2|)) - exp (-(a * (d / 4)))) 0|
      ≤ |(exp (-(a * |x - d / 2|)) - exp (-(a * (d / 4))))
          - (exp (-(a * |y - d / 2|)) - exp (-(a * (d / 4))))| := abs_max_sub_max_le_abs _ _ _
    _ = |exp (-(a * |x - d / 2|)) - exp (-(a * |y - d / 2|))| := by congr 1; ring
    _ ≤ a * |(|x - d / 2| - |y - d / 2|)| := abs_exp_neg_sub_le ha (abs_nonneg _) (abs_nonneg _)
    _ ≤ a * |x - y| := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        calc |(|x - d / 2| - |y - d / 2|)| ≤ |(x - d / 2) - (y - d / 2)| :=
              abs_abs_sub_abs_le_abs_sub _ _
          _ = |x - y| := by congr 1; ring

lemma continuous_truncExp {a : ℝ} (ha : 0 ≤ a) (d : ℝ) : Continuous (truncExp a d) :=
  (lipschitzWith_truncExp ha d).continuous

/-- **Step 1.** The truncated exponential is an admissible test on `(0,d)`. -/
lemma isTest_truncExp {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) : IsTest (truncExp a d) 0 d where
  lipschitz := ⟨_, lipschitzWith_truncExp ha d⟩
  nonneg := truncExp_nonneg a d
  support := by
    refine ⟨d / 4, 3 * d / 4, by linarith, by linarith, fun x hx => truncExp_eq_zero ha ?_⟩
    rcases not_and_or.mp hx with h | h
    · exact le_abs.mpr (Or.inr (by linarith [not_le.mp h]))
    · exact le_abs.mpr (Or.inl (by linarith [not_le.mp h]))

lemma truncExpMaj_of_mem {a d x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (d / 4) (3 * d / 4)) :
    truncExpMaj a d x = exp (-(a * |x - d / 2|)) := by
  have hle : |x - d / 2| ≤ d / 4 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [truncExpMaj, indicator_of_mem hx, truncExp_eq_of_le ha hle]; ring

lemma truncExpMaj_nonneg (a d x : ℝ) : 0 ≤ truncExpMaj a d x :=
  add_nonneg (truncExp_nonneg a d x) (indicator_nonneg (fun _ _ => (exp_pos _).le) x)

lemma truncExp_le_maj (a d x : ℝ) : truncExp a d x ≤ truncExpMaj a d x :=
  le_add_of_nonneg_right (indicator_nonneg (fun _ _ => (exp_pos _).le) x)

lemma truncExpMaj_le_one {a d : ℝ} (ha : 0 ≤ a) (x : ℝ) : truncExpMaj a d x ≤ 1 := by
  by_cases hx : x ∈ Icc (d / 4) (3 * d / 4)
  · rw [truncExpMaj_of_mem ha hx]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (abs_nonneg _)))
  · rw [truncExpMaj, indicator_of_notMem hx, add_zero]; exact truncExp_le_one ha x

lemma hasDerivAt_rise (a d x : ℝ) : HasDerivAt (fun y => -(a * (d / 2 - y))) a x := by
  have := ((hasDerivAt_id' x).const_mul a).sub_const (a * (d / 2))
  convert this using 1
  · funext y; ring
  · ring

lemma hasDerivAt_fall (a d x : ℝ) : HasDerivAt (fun y => -(a * (y - d / 2))) (-a) x := by
  have := ((hasDerivAt_id' x).const_mul (-a)).add_const (a * (d / 2))
  convert this using 1
  · funext y; ring
  · ring

/-- **Step 2.** `|h'(x)| ≤ a k(x)` for every `x`. -/
lemma abs_deriv_truncExp_le {a d : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |deriv (truncExp a d) x| ≤ a * truncExpMaj a d x := by
  have hR : 0 ≤ a * truncExpMaj a d x := mul_nonneg ha (truncExpMaj_nonneg a d x)
  suffices key : ∃ v, HasDerivWithinAt (truncExp a d) v (Ici x) x ∧ |v| ≤ a * truncExpMaj a d x by
    obtain ⟨v, hv, hvb⟩ := key
    by_cases hdiff : DifferentiableAt ℝ (truncExp a d) x
    · rw [(uniqueDiffWithinAt_Ici x).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hv]; exact hvb
    · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]; exact hR
  set E := exp (-(a * (d / 4)))
  by_cases hout : x < d / 4 ∨ 3 * d / 4 ≤ x
  · -- `h` vanishes on a right neighbourhood of `x`
    refine ⟨0, (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_, by
      rw [abs_zero]; exact hR⟩
    · rcases hout with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
        exact truncExp_eq_zero ha (le_abs.mpr (Or.inr (by linarith [mem_Iio.mp hy])))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact truncExp_eq_zero ha (le_abs.mpr (Or.inl (by linarith [mem_Ici.mp hy])))
    · rcases hout with h | h
      · exact truncExp_eq_zero ha (le_abs.mpr (Or.inr (by linarith)))
      · exact truncExp_eq_zero ha (le_abs.mpr (Or.inl (by linarith)))
  push Not at hout
  obtain ⟨h1, h2⟩ := hout
  have hI : x ∈ Icc (d / 4) (3 * d / 4) := ⟨h1, h2.le⟩
  rcases lt_or_ge x (d / 2) with hx | hx
  · -- rising half: `h(y) = e^{−a(d/2−y)} − E`
    have hg : HasDerivAt (fun y => exp (-(a * (d / 2 - y))) - E) (a * exp (-(a * (d / 2 - x)))) x := by
      exact ((hasDerivAt_rise a d x).exp.sub_const E).congr_deriv (by ring)
    have heq : ∀ y, d / 4 ≤ y → y ≤ d / 2 → truncExp a d y = exp (-(a * (d / 2 - y))) - E := by
      intro y hy1 hy2
      have habs : |y - d / 2| = d / 2 - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [truncExp_eq_of_le ha (by rw [habs]; linarith), habs]
    refine ⟨_, hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq x h1 hx.le), ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hy'
      exact heq y (le_trans h1 hy) (mem_Iio.mp hy').le
    · have habs : |x - d / 2| = d / 2 - x := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [truncExpMaj_of_mem ha hI, habs, abs_of_nonneg (mul_nonneg ha (exp_pos _).le)]
  · -- falling half: `h(y) = e^{−a(y−d/2)} − E`
    have hg : HasDerivAt (fun y => exp (-(a * (y - d / 2))) - E) (-(a * exp (-(a * (x - d / 2))))) x := by
      exact ((hasDerivAt_fall a d x).exp.sub_const E).congr_deriv (by ring)
    have heq : ∀ y, d / 2 ≤ y → y ≤ 3 * d / 4 → truncExp a d y = exp (-(a * (y - d / 2))) - E := by
      intro y hy1 hy2
      have habs : |y - d / 2| = y - d / 2 := abs_of_nonneg (by linarith)
      rw [truncExp_eq_of_le ha (by rw [habs]; linarith), habs]
    refine ⟨_, hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq x hx h2.le), ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with y hy hy'
      exact heq y (le_trans hx hy) (mem_Iio.mp hy').le
    · have habs : |x - d / 2| = x - d / 2 := abs_of_nonneg (by linarith)
      rw [truncExpMaj_of_mem ha hI, habs, abs_neg, abs_of_nonneg (mul_nonneg ha (exp_pos _).le)]

lemma abs_deriv_truncExp_le_a {a d : ℝ} (ha : 0 ≤ a) (x : ℝ) : |deriv (truncExp a d) x| ≤ a :=
  (abs_deriv_truncExp_le ha x).trans (by
    simpa using mul_le_mul_of_nonneg_left (truncExpMaj_le_one (d := d) ha x) ha)

/-! ## One-dimensional integrals -/

/-- **Step 3a.** `∫₀^d h = 2a⁻¹(1 − (1 + a d/4) e^{−a d/4})`. -/
lemma integral_truncExp {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∫ x in Icc 0 d, truncExp a d x =
      2 / a * (1 - (1 + a * (d / 4)) * exp (-(a * (d / 4)))) := by
  set E := exp (-(a * (d / 4))) with hE
  have hc := continuous_truncExp ha.le d
  have hii : ∀ u v : ℝ, IntervalIntegrable (truncExp a d) volume u v :=
    fun u v => hc.intervalIntegrable u v
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (3 * d / 4)) (hii _ d),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (d / 2)) (hii _ (3 * d / 4)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (d / 4)) (hii _ (d / 2))]
  -- the two outer pieces vanish
  have hz1 : ∫ x in (0 : ℝ)..(d / 4), truncExp a d x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    exact truncExp_eq_zero ha.le (le_abs.mpr (Or.inr (by linarith [hy.2])))
  have hz2 : ∫ x in (3 * d / 4)..d, truncExp a d x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    exact truncExp_eq_zero ha.le (le_abs.mpr (Or.inl (by linarith [hy.1])))
  -- rising half
  have hr : ∫ x in (d / 4)..(d / 2), truncExp a d x = (1 - E) / a - E * (d / 4) := by
    rw [intervalIntegral.integral_congr (g := fun y => exp (-(a * (d / 2 - y))) - E)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => exp (-(a * (d / 2 - y))) / a - E * y)]
      · simp only [sub_self, mul_zero, neg_zero, exp_zero]
        have : d / 2 - d / 4 = d / 4 := by ring
        rw [this, ← hE]; field_simp; ring
      · intro y _
        exact (((hasDerivAt_rise a d y).exp.div_const a).sub ((hasDerivAt_id' y).const_mul E)).congr_deriv
          (by field_simp)
      · exact (by fun_prop : Continuous fun y => exp (-(a * (d / 2 - y))) - E).intervalIntegrable _ _
    · intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have habs : |y - d / 2| = d / 2 - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hy.2])
      simp only
      rw [truncExp_eq_of_le ha.le (by rw [habs]; linarith [hy.1]), habs]
  -- falling half
  have hf : ∫ x in (d / 2)..(3 * d / 4), truncExp a d x = (1 - E) / a - E * (d / 4) := by
    rw [intervalIntegral.integral_congr (g := fun y => exp (-(a * (y - d / 2))) - E)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => -exp (-(a * (y - d / 2))) / a - E * y)]
      · simp only [sub_self, mul_zero, neg_zero, exp_zero]
        have : 3 * d / 4 - d / 2 = d / 4 := by ring
        rw [this, ← hE]; field_simp; ring
      · intro y _
        exact (((hasDerivAt_fall a d y).exp.neg.div_const a).sub ((hasDerivAt_id' y).const_mul E)).congr_deriv
          (by field_simp)
      · exact (by fun_prop : Continuous fun y => exp (-(a * (y - d / 2))) - E).intervalIntegrable _ _
    · intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have habs : |y - d / 2| = y - d / 2 := abs_of_nonneg (by linarith [hy.1])
      simp only
      rw [truncExp_eq_of_le ha.le (by rw [habs]; linarith [hy.2]), habs]
  rw [hz1, hr, hf, hz2]
  field_simp; ring

/-- **Step 3b.** `∫₀^d k = ∫₀^d h + E·d/2`. -/
lemma integral_truncExpMaj {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    ∫ x in Icc 0 d, truncExpMaj a d x =
      (∫ x in Icc 0 d, truncExp a d x) + exp (-(a * (d / 4))) * (d / 2) := by
  have hint1 : IntegrableOn (truncExp a d) (Icc 0 d) :=
    (continuous_truncExp ha d).integrableOn_Icc
  have hint2 : IntegrableOn ((Icc (d / 4) (3 * d / 4)).indicator fun _ => exp (-(a * (d / 4))))
      (Icc 0 d) :=
    (integrableOn_const (by simp)).indicator measurableSet_Icc
  unfold truncExpMaj
  rw [integral_add hint1 hint2, setIntegral_indicator measurableSet_Icc, setIntegral_const,
    Icc_inter_Icc, max_eq_right (by linarith), min_eq_right (by linarith),
    Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  ring

/-! ## Assembly -/

lemma setIntegral_rect_prod (g₁ g₂ : ℝ → ℝ) (d : ℝ) :
    ∫ p in rect 0 d 0 d, g₁ p.1 * g₂ p.2 =
      (∫ x in Icc 0 d, g₁ x) * ∫ y in Icc 0 d, g₂ y := by
  rw [rect, Measure.volume_eq_prod, setIntegral_prod_mul]

/-- **The integral half of Lemma `lem:test` (c177b85).** -/
theorem testIntegral : TestIntegralStmt := by
  intro d c ε θ' f hd hc hε hf hfb hweak a ℓ ha hℓ
  subst hℓ
  have ha0 : 0 < a := by rw [ha]; exact sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = c / 2 := by rw [ha]; exact sq_sqrt (by positivity)
  set E := exp (-(a * (d / 4))) with hE
  set H := 2 / a * (1 - (1 + a * (d / 4)) * E) with hH
  set h := truncExp a d with hh
  set k := truncExpMaj a d with hk
  set h' := deriv h with hh'
  have hR := measurableSet_rect 0 d 0 d
  -- measurability and bounds
  have hmh : Measurable h := (continuous_truncExp ha0.le d).measurable
  have hmk : Measurable k :=
    hmh.add (measurable_const.indicator measurableSet_Icc)
  have hmh' : Measurable h' := measurable_deriv h
  have hf0 : ∀ p ∈ rect 0 d 0 d, 0 ≤ f p := fun p hp => hε.le.trans (hfb p hp).1
  have hfθ : ∀ p ∈ rect 0 d 0 d, |f p| ≤ θ' := fun p hp => by
    rw [abs_of_nonneg (hf0 p hp)]; exact (hfb p hp).2
  have h0 : ∀ x, 0 ≤ h x := truncExp_nonneg a d
  have h1 : ∀ x, h x ≤ 1 := truncExp_le_one ha0.le
  have k0 : ∀ x, 0 ≤ k x := truncExpMaj_nonneg a d
  have k1 : ∀ x, k x ≤ 1 := truncExpMaj_le_one ha0.le
  have hk_h : ∀ x, h x ≤ k x := truncExp_le_maj a d
  have hd1 : ∀ x, |h' x| ≤ a * k x := abs_deriv_truncExp_le ha0.le
  have hda : ∀ x, |h' x| ≤ a := abs_deriv_truncExp_le_a ha0.le
  have hhh0 : ∀ p : ℝ × ℝ, 0 ≤ h p.1 * h p.2 := fun p => mul_nonneg (h0 _) (h0 _)
  have hhh1 : ∀ p : ℝ × ℝ, |h p.1 * h p.2| ≤ 1 := fun p => by
    rw [abs_of_nonneg (hhh0 p)]; exact (mul_le_mul (h1 _) (h1 _) (h0 _) zero_le_one).trans (by norm_num)
  have hkk1 : ∀ p : ℝ × ℝ, |k p.1 * k p.2| ≤ 1 := fun p => by
    rw [abs_of_nonneg (mul_nonneg (k0 _) (k0 _))]; exact (mul_le_mul (k1 _) (k1 _) (k0 _) zero_le_one).trans (by norm_num)
  have hR0 : ∀ p : ℝ × ℝ, 0 ≤ k p.1 * k p.2 - h p.1 * h p.2 := fun p =>
    sub_nonneg.mpr (mul_le_mul (hk_h _) (hk_h _) (h0 _) (k0 _))
  -- integrability on the square
  have iHH : IntegrableOn (fun p : ℝ × ℝ => h p.1 * h p.2) (rect 0 d 0 d) :=
    integrableOn_rect_of_bound (M := 1) (by fun_prop) fun p _ => hhh1 p
  have iKK : IntegrableOn (fun p : ℝ × ℝ => k p.1 * k p.2) (rect 0 d 0 d) :=
    integrableOn_rect_of_bound (M := 1) (by fun_prop) fun p _ => hkk1 p
  have ifHH : IntegrableOn (fun p => f p * (h p.1 * h p.2)) (rect 0 d 0 d) :=
    integrableOn_rect_of_bound (M := θ' * 1) (by fun_prop) fun p hp => by
      rw [abs_mul]; exact mul_le_mul (hfθ p hp) (hhh1 p) (abs_nonneg _) ((abs_nonneg _).trans (hfθ p hp))
  have ifKK : IntegrableOn (fun p => f p * (k p.1 * k p.2)) (rect 0 d 0 d) :=
    integrableOn_rect_of_bound (M := θ' * 1) (by fun_prop) fun p hp => by
      rw [abs_mul]; exact mul_le_mul (hfθ p hp) (hkk1 p) (abs_nonneg _) ((abs_nonneg _).trans (hfθ p hp))
  have ifR : IntegrableOn (fun p => f p * (k p.1 * k p.2 - h p.1 * h p.2)) (rect 0 d 0 d) := by
    have := ifKK.sub ifHH
    refine this.congr_fun (fun p _ => ?_) hR
    simp only [Pi.sub_apply]; ring
  have iR : IntegrableOn (fun p : ℝ × ℝ => k p.1 * k p.2 - h p.1 * h p.2) (rect 0 d 0 d) :=
    iKK.sub iHH
  have ifD : IntegrableOn (fun p => f p * (h' p.1 * h' p.2)) (rect 0 d 0 d) :=
    integrableOn_rect_of_bound (M := θ' * (a * a)) (by fun_prop) fun p hp => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hfθ p hp) (mul_le_mul (hda _) (hda _) (abs_nonneg _) ha0.le)
        (by positivity) ((abs_nonneg _).trans (hfθ p hp))
  -- the one-dimensional and product integrals
  have hIh : ∫ x in Icc 0 d, h x = H := integral_truncExp ha0 hd
  have hIk : ∫ x in Icc 0 d, k x = H + E * (d / 2) := by
    rw [hk, integral_truncExpMaj ha0.le hd, ← hh, hIh]
  have hHH : ∫ p in rect 0 d 0 d, h p.1 * h p.2 = H ^ 2 := by
    rw [setIntegral_rect_prod, hIh, sq]
  have hKK : ∫ p in rect 0 d 0 d, k p.1 * k p.2 = (H + E * (d / 2)) ^ 2 := by
    rw [setIntegral_rect_prod, hIk, sq]
  set J := ∫ p in rect 0 d 0 d, f p * (h p.1 * h p.2) with hJ
  set X := ∫ p in rect 0 d 0 d, f p * (k p.1 * k p.2 - h p.1 * h p.2) with hX
  -- (i) the weak inequality: `c J ≤ ∫ f h'⊗h'`
  have hw := hweak h h (isTest_truncExp ha0.le hd) (isTest_truncExp ha0.le hd)
  have hw' : c * J ≤ ∫ p in rect 0 d 0 d, f p * (h' p.1 * h' p.2) := by
    rw [hJ, ← integral_const_mul]
    convert hw using 2; funext p; ring
  -- (ii) `ε H² ≤ J`
  have hεJ : ε * H ^ 2 ≤ J := by
    rw [← hHH, ← integral_const_mul]
    refine setIntegral_mono_on (iHH.const_mul ε) ifHH hR fun p hp => ?_
    exact mul_le_mul_of_nonneg_right (hfb p hp).1 (hhh0 p)
  -- (iii) `∫ f h'⊗h' ≤ a² (J + X)`
  have hDJ : ∫ p in rect 0 d 0 d, f p * (h' p.1 * h' p.2) ≤ a ^ 2 * (J + X) := by
    have hsplit : J + X = ∫ p in rect 0 d 0 d, f p * (k p.1 * k p.2) := by
      rw [hJ, hX, ← integral_add ifHH ifR]; congr 1; funext p; ring
    rw [hsplit, ← integral_const_mul]
    refine setIntegral_mono_on ifD (ifKK.const_mul _) hR fun p hp => ?_
    have hprod : h' p.1 * h' p.2 ≤ (a * k p.1) * (a * k p.2) := by
      calc h' p.1 * h' p.2 ≤ |h' p.1 * h' p.2| := le_abs_self _
        _ = |h' p.1| * |h' p.2| := abs_mul _ _
        _ ≤ (a * k p.1) * (a * k p.2) :=
            mul_le_mul (hd1 _) (hd1 _) (abs_nonneg _) (mul_nonneg ha0.le (k0 _))
    calc f p * (h' p.1 * h' p.2) ≤ f p * ((a * k p.1) * (a * k p.2)) :=
          mul_le_mul_of_nonneg_left hprod (hf0 p hp)
      _ = a ^ 2 * (f p * (k p.1 * k p.2)) := by ring
  -- (iv) `X ≤ θ' ((H + E d/2)² − H²)`
  have hXθ : X ≤ θ' * ((H + E * (d / 2)) ^ 2 - H ^ 2) := by
    rw [← hKK, ← hHH, ← integral_sub iKK iHH, ← integral_const_mul]
    refine setIntegral_mono_on ifR (iR.const_mul _) hR fun p hp => ?_
    exact mul_le_mul_of_nonneg_right (hfb p hp).2 (hR0 p)
  -- combine: `c J ≤ (c/2)(J + X)` gives `J ≤ X`
  have hJX : J ≤ X := by
    have h3 : c * J ≤ c / 2 * (J + X) := by rw [← ha2]; exact hw'.trans hDJ
    nlinarith
  calc ε * H ^ 2 ≤ J := hεJ
    _ ≤ X := hJX
    _ ≤ θ' * ((H + E * (d / 2)) ^ 2 - H ^ 2) := hXθ
    _ = θ' * (4 * (d / 4) * E * H + 4 * (d / 4) ^ 2 * E ^ 2) := by ring

end QHTSmooth
