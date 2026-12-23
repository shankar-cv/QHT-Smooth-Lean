/-
# The one-sided estimate by endpoint averaging ((S3), P-13)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at 1ec3eb3, "Proof of the rectangle and square
estimates" in §2, with the constants `(eq:constants)` there. Statement approved in
`Notes/SquareEstimate.md` §17 (S3); frozen.

This is a second proof of Proposition `thm:one-sided`, along the paper's current route:
`productSelection` (`lem:product`), then `endpoint_iteration` with `ρ = w₀ sin g`, `H = J = 0`.
It does not use the compression route, which proves `one_sided_estimate` with other constants.
-/
import QHTSmooth.SquareEstimate.VCExp

open Real MeasureTheory Set

namespace QHTSmooth

/-- `sin x ≥ sin ε` for `x ∈ [ε, π - ε]`, `0 ≤ ε`. -/
lemma sin_le_sin_of_mem {ε x : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ x) (h2 : x ≤ π - ε) :
    sin ε ≤ sin x := by
  rcases le_total x (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h h1
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-- **Proposition `thm:one-sided`**, proved along the paper's route (endpoint averaging), with the
paper's constants `(eq:constants)`: `C = 2048π`, `α = (log 2) √c_θ / (8√512)`. -/
theorem one_sided_estimate_ea {s₁ s₂ w₀ ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hw : 0 < w₀) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s₁ 0 s₂)) (hA : AngleIn ω s₁ s₂ ε)
    (hlaw : OneSidedLaw ω s₁ s₂ w₀) :
    ε ≤ 2048 * π * exp (-(log 2 * sqrt cTheta / (8 * sqrt 512) * sqrt (w₀ * s₁ * s₂))) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hc0 := cTheta_pos
  -- Lemma `lem:product`
  obtain ⟨g, S₁, S₂, hgc, hgA, hglaw, hK₁, hK₂, hsub₁, hsub₂, hm₁, hm₂, hgθ⟩ :=
    productSelection s₁ s₂ w₀ ε ω hs₁ hs₂ hw hε hε' hcont hA hlaw
  change s₁ / 64 ≤ volume.real S₁ at hm₁
  change s₂ / 8 ≤ volume.real S₂ at hm₂
  set m₁ := volume.real S₁ with hm₁_def
  set m₂ := volume.real S₂ with hm₂_def
  have hm₁0 : 0 < m₁ := lt_of_lt_of_le (by positivity) hm₁
  have hm₂0 : 0 < m₂ := lt_of_lt_of_le (by positivity) hm₂
  have hmm : s₁ * s₂ ≤ 512 * (m₁ * m₂) := by
    have := mul_le_mul hm₁ hm₂ (by positivity) hm₁0.le
    linarith
  -- the density `ρ = w₀ sin g`
  have hρc : ContinuousOn (fun p => w₀ * sin (g p)) (rect 0 s₁ 0 s₂) :=
    continuousOn_const.mul (continuous_sin.comp_continuousOn hgc)
  have hρi : IntegrableOn (fun p => w₀ * sin (g p)) (rect 0 s₁ 0 s₂) :=
    hρc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsinε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith [pi_pos])
  have hρlow : ∀ p ∈ rect 0 s₁ 0 s₂, w₀ * sin ε ≤ w₀ * sin (g p) := fun p hp =>
    mul_le_mul_of_nonneg_left (sin_le_sin_of_mem hε.le (hgA p hp).1 (hgA p hp).2) hw.le
  -- the step length `h = (w₀ c_θ m₁ m₂)^(-1/2) = 1/q`
  set q := sqrt (w₀ * cTheta * (m₁ * m₂)) with hq_def
  have hqarg : 0 < w₀ * cTheta * (m₁ * m₂) := by positivity
  have hq : 0 < q := sqrt_pos.2 hqarg
  have hq2 : q ^ 2 = w₀ * cTheta * (m₁ * m₂) := sq_sqrt hqarg.le
  obtain ⟨a₁, b₁, a₂, b₂, hP, hab₁, hab₂, hit⟩ := endpoint_iteration
    (g := g) (ρ := fun p => w₀ * sin (g p)) (H := fun _ => 0) (J := fun _ => 0)
    (A₀ := 1 / (w₀ * cTheta)) (B₀ := 0) (h := 1 / q) hgc hρc continuousOn_const continuousOn_const
    (fun p hp => hε.le.trans (hgA p hp).1)
    (fun p hp => (mul_pos hw hsinε).le.trans (hρlow p hp))
    (fun u₁ u₂ v₁ v₂ hP => by
      have := hglaw u₁ u₂ v₁ v₂ hP
      simpa [flux, integral_const_mul] using this)
    hK₁ hK₂ hsub₁ hsub₂ (by positivity) le_rfl
    (by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have e1 := chord_bound (hε.le.trans (hgA _ ⟨hsub₁ hu, hsub₂ hv⟩).1) (hgθ u hu v hv)
      have e2 := mul_le_mul_of_nonneg_left e1 hw.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith)
    (by simp) (by simp) rfl rfl hm₁0 hm₂0 (by positivity)
    (by
      have : 1 / (w₀ * cTheta) / ((1 / q) ^ 2 * m₁ * m₂) = 1 := by
        rw [one_div_pow, hq2]; field_simp
      rw [zero_div, zero_div, add_zero, add_zero]
      exact this.le)
  -- the inner mass from below, the total mass from above
  have hlow : m₁ / 2 * (m₂ / 2) * (w₀ * sin ε) ≤ ∫ p in rect a₁ b₁ a₂ b₂, w₀ * sin (g p) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hab₁ hab₂ (by positivity) (by linarith)) (by positivity)).trans
      (mul_area_le_integral hP.2.1 hP.2.2.2.2.1 (hρi.mono_set hP.subset)
        fun p hp => hρlow p (hP.subset hp))
  have hup : ∫ p in rect 0 s₁ 0 s₂, w₀ * sin (g p) ≤ s₁ * s₂ * w₀ := by
    have := mul_area_le_integral (c := -w₀) hs₁.le hs₂.le hρi.neg fun p _ => by
      have := mul_le_mul_of_nonneg_left (sin_le_one (g p)) hw.le
      simp only [Pi.neg_apply]
      linarith
    simp only [Pi.neg_apply, integral_neg, sub_zero] at this
    linarith
  -- `2ⁿ sin ε ≤ 2048`
  set n := ⌊1 / (8 * (1 / q))⌋₊ with hn_def
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hsin : 2 ^ n * sin ε ≤ 2048 := by
    have h1 : 2 ^ n * (m₁ / 2 * (m₂ / 2) * (w₀ * sin ε)) ≤ s₁ * s₂ * w₀ :=
      (mul_le_mul_of_nonneg_left hlow h2n.le).trans (hit.trans hup)
    have h2 : s₁ * s₂ * w₀ ≤ 512 * (m₁ * m₂) * w₀ := mul_le_mul_of_nonneg_right hmm hw.le
    have h3 : 2 ^ n * sin ε * (m₁ * m₂ * w₀) ≤ 2048 * (m₁ * m₂ * w₀) := by
      calc _ = 4 * (2 ^ n * (m₁ / 2 * (m₂ / 2) * (w₀ * sin ε))) := by ring
        _ ≤ 4 * (512 * (m₁ * m₂) * w₀) := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hε2 : 2 ^ n * ε ≤ 1024 * π := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_sin hε.le hε') h2n.le
    have h2 : 2 ^ n * (2 / π * ε) = 2 / π * (2 ^ n * ε) := by ring
    rw [h2] at h1
    have h3 := h1.trans hsin
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h3
    linarith
  -- the number of steps: `n ≥ q/8 - 1`
  have hn : q / 8 - 1 ≤ (n : ℝ) := by
    have e : 1 / (8 * (1 / q)) = q / 8 := by field_simp
    have := Nat.lt_floor_add_one (1 / (8 * (1 / q)))
    rw [← hn_def, e] at this
    linarith
  have hpow : exp (log 2 * (q / 8)) / 2 ≤ 2 ^ n := by
    have e : exp (log 2 * (q / 8)) / 2 = exp (log 2 * (q / 8 - 1)) := by
      rw [mul_sub, mul_one, exp_sub, exp_log (by norm_num)]
    rw [e, ← rpow_natCast 2 n, rpow_def_of_pos (by norm_num)]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hlog.le)
  -- the exponent: `q ≥ √c_θ √(w₀ s₁ s₂) / √512`
  have hqlow : sqrt cTheta * sqrt (w₀ * s₁ * s₂) / sqrt 512 ≤ q := by
    rw [← sqrt_mul hc0.le, ← sqrt_div (by positivity)]
    apply sqrt_le_sqrt
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hmm (mul_pos hw hc0).le
    linarith
  have hexp : log 2 * sqrt cTheta / (8 * sqrt 512) * sqrt (w₀ * s₁ * s₂) ≤ log 2 * (q / 8) := by
    calc _ = log 2 * (sqrt cTheta * sqrt (w₀ * s₁ * s₂) / sqrt 512 / 8) := by
          field_simp
      _ ≤ _ := by gcongr
  -- conclusion
  set X := log 2 * sqrt cTheta / (8 * sqrt 512) * sqrt (w₀ * s₁ * s₂)
  have hX : exp X / 2 ≤ 2 ^ n := le_trans (by gcongr) hpow
  have hfin : exp X * ε ≤ 2048 * π := by
    have := mul_le_mul_of_nonneg_right hX hε.le
    linarith
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  linarith

/-- The absolute constants in `(eq:constants)` of the endpoint-averaging proof. -/
theorem constants_ea_ok :
    1 < 2048 * π ∧ 0 < log 2 * sqrt cTheta / (8 * sqrt 512) := by
  have hc := cTheta_pos
  have hlog : 0 < log 2 := log_pos (by norm_num)
  constructor
  · linarith [pi_gt_three]
  · positivity

/-- **Proposition `thm:square`** with the journal's endpoint-averaging constants
(`eq:constants`, QHT-Smooth bff427f, live TeX blob b4c34c2). -/
theorem square_estimate_ea {s ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s 0 s)) (hA : AngleIn ω s s ε)
    (hH : RectIdentity ω s s) :
    ε ≤ 2048 * π * exp (-(log 2 * sqrt cTheta / (8 * sqrt 512) * s)) := by
  have h := one_sided_estimate_ea hs hs (by norm_num) hε hε' hcont hA
    (oneSidedLaw_of_rectIdentity hH)
  rw [one_mul, sqrt_mul_self hs.le] at h
  exact h

end QHTSmooth
