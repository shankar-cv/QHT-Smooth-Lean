/-
# The exponential bound in variable curvature, modulo geometry ((T2), P-10, second half)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at facee23, Theorem `prop:vc-exp`, paragraph
"The iteration". Statement approved in `Notes/SquareEstimate.md` §17 (T2).

`vc_exp_square` is proved from the **named background hypothesis** `VCSquare` (`ProductVC.lean`).
Lean does not check that an immersion satisfies it.

With `s = r/4`, the product selection gives `|S₁|, |S₂| ≥ s/128`. The iteration (S2) runs with
`A₀ = 4/(c_θ κ²)`, `B₀ = L/κ²` and `h = 1024/(κ s)`. This is the paper's `h = 512/(κ r₁)`, since
`s = 2 r₁`.
-/
import QHTSmooth.SquareEstimate.ProductVC
import QHTSmooth.SquareEstimate.Iteration

open Real MeasureTheory Set

namespace QHTSmooth

/-- `c_θ = 2√2/(3π) ≥ 1/4`. -/
lemma quarter_le_cTheta : 1 / 4 ≤ cTheta := by
  have h1 : sin theta = √2 / 2 := by
    rw [show theta = π - π / 4 by unfold theta; ring, sin_pi_sub, sin_pi_div_four]
  have h2 : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  rw [cTheta, le_div_iff₀ theta_pos, h1, theta]
  linarith [pi_lt_d2]

/-- A lower bound for the integral over a rectangle from a pointwise one. -/
lemma mul_area_le_integral {ψ : ℝ × ℝ → ℝ} {c u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hψ : IntegrableOn ψ (rect u₁ u₂ v₁ v₂)) (h : ∀ p ∈ rect u₁ u₂ v₁ v₂, c ≤ ψ p) :
    (u₂ - u₁) * (v₂ - v₁) * c ≤ ∫ p in rect u₁ u₂ v₁ v₂, ψ p := by
  have hfin : volume (rect u₁ u₂ v₁ v₂) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have harea : volume.real (rect u₁ u₂ v₁ v₂) = (u₂ - u₁) * (v₂ - v₁) := by
    rw [rect, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le hu,
      Real.volume_real_Icc_of_le hv]
  have := setIntegral_mono_on (μ := volume) (integrableOn_const hfin) hψ
    (measurableSet_rect _ _ _ _) h
  rwa [setIntegral_const, harea, smul_eq_mul] at this

/-- **Theorem `prop:vc-exp`, conditional on `VCSquare`**: `M/κ ≥ ½ exp((log 2/2¹⁵) κ r)`
when `8 L r ≤ 1`. -/
theorem vc_exp_square {r κ L M : ℝ} {ω ψ H J : ℝ × ℝ → ℝ} (hr : 0 < r) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hM : 0 < M) (hLr : 8 * L * r ≤ 1) (hQ : VCSquare (r / 4) κ L M ω ψ H J) :
    exp (log 2 / 2 ^ 15 * κ * r) / 2 ≤ M / κ := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hs : 0 < r / 4 := by positivity
  have hLs : 32 * L * (r / 4) ≤ 1 := by linarith
  have hMκ : 1 ≤ M / κ := by
    have := (hQ.sin_lower (0, 0) ⟨⟨le_rfl, hs.le⟩, ⟨le_rfl, hs.le⟩⟩).trans (sin_le_one _)
    rw [div_le_one hM] at this
    rwa [one_le_div hκ]
  rcases le_or_gt (κ * r) (2 ^ 15) with hsmall | hbig
  · -- `κ r ≤ 2¹⁵`: the bound is `≤ 1`
    have h1 : log 2 / 2 ^ 15 * κ * r ≤ log 2 := by
      rw [show log 2 / 2 ^ 15 * κ * r = log 2 * (κ * r) / 2 ^ 15 by ring,
        div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsmall hlog.le
    have h2 := exp_le_exp.2 h1
    rw [exp_log (by norm_num)] at h2
    linarith
  · -- `κ r > 2¹⁵`: run the iteration
    obtain ⟨ω', ψ', H', J', S₁, S₂, hQ', hS₁, hS₂, hS₁', hS₂', hm₁, hm₂, hθ⟩ :=
      productSelectionVC hs hL hLs hQ
    set s := r / 4 with hs_def
    have hκs : 2 ^ 13 < κ * s := by
      rw [hs_def]; norm_num at hbig ⊢; linarith
    have hκs0 : 0 < κ * s := by positivity
    have hLκ : L ≤ κ / 8 := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (not_le.1 hcon) hr
      norm_num at hbig
      linarith
    have hc := quarter_le_cTheta
    have hc0 := cTheta_pos
    set m₁ := volume.real S₁
    set m₂ := volume.real S₂
    have hm₁0 : 0 < m₁ := lt_of_lt_of_le (by positivity) hm₁
    have hm₂0 : 0 < m₂ := lt_of_lt_of_le (by positivity) hm₂
    set h := 1024 / (κ * s) with hh_def
    have hh : 0 < h := by positivity
    have hδ : ∀ m, s / 128 ≤ m → 8 / κ ≤ h * m := fun m hm => by
      calc 8 / κ = h * (s / 128) := by rw [hh_def]; field_simp; norm_num
        _ ≤ h * m := mul_le_mul_of_nonneg_left hm hh.le
    have hδ₁ := hδ m₁ hm₁
    have hδ₂ := hδ m₂ (by linarith)
    have hcoef : 4 / (cTheta * κ ^ 2) / (h ^ 2 * m₁ * m₂) + L / κ ^ 2 / (h * m₁) +
        L / κ ^ 2 / (h * m₂) ≤ 1 := by
      have h8 : 0 < 8 / κ := by positivity
      have t1 : 4 / (cTheta * κ ^ 2) / (h ^ 2 * m₁ * m₂) ≤ 1 / 4 := by
        calc 4 / (cTheta * κ ^ 2) / (h ^ 2 * m₁ * m₂)
            ≤ 4 / (cTheta * κ ^ 2) / (8 / κ * (8 / κ)) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              calc 8 / κ * (8 / κ) ≤ (h * m₁) * (h * m₂) :=
                    mul_le_mul hδ₁ hδ₂ h8.le (by positivity)
                _ = h ^ 2 * m₁ * m₂ := by ring
          _ = 1 / (16 * cTheta) := by field_simp; norm_num
          _ ≤ 1 / 4 := by
              apply one_div_le_one_div_of_le (by norm_num)
              linarith
      have t2 : ∀ δ, 8 / κ ≤ δ → L / κ ^ 2 / δ ≤ 1 / 64 := fun δ hδ => by
        calc L / κ ^ 2 / δ ≤ L / κ ^ 2 / (8 / κ) :=
              div_le_div_of_nonneg_left (by positivity) h8 hδ
          _ = L / (8 * κ) := by field_simp
          _ ≤ 1 / 64 := by
              rw [div_le_iff₀ (by positivity)]
              linarith
      linarith [t2 _ hδ₁, t2 _ hδ₂]
    obtain ⟨a₁, b₁, a₂, b₂, hP, hab₁, hab₂, hit⟩ := endpoint_iteration
      (g := ω') (ρ := ψ') (H := H') (J := J') (A₀ := 4 / (cTheta * κ ^ 2)) (B₀ := L / κ ^ 2)
      (h := h) hQ'.cont.1 hQ'.cont.2.1 hQ'.cont.2.2.1 hQ'.cont.2.2.2
      (fun p hp => (hQ'.angle p hp).1.le) (fun p hp => hQ'.density_nonneg hp)
      (fun _ _ _ _ hP => (hQ'.law _ _ _ _ hP).ge) hS₁ hS₂ hS₁' hS₂' (by positivity)
      (by positivity)
      (by
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        have hp : ((u, v) : ℝ × ℝ) ∈ rect 0 s 0 s := ⟨hS₁' hu, hS₂' hv⟩
        have e1 := chord_bound (hQ'.angle _ hp).1.le (hθ u hu v hv)
        have e2 := hQ'.density _ hp
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have e3 := mul_le_mul_of_nonneg_left e1 (sq_nonneg κ)
        linarith)
      (fun p hp => (hQ'.flux_rel p hp).1) (fun p hp => (hQ'.flux_rel p hp).2)
      rfl rfl hm₁0 hm₂0 hh hcoef
    -- the mass on `Q_{1/4}` from below
    have hlow : κ ^ 3 * s ^ 2 / (2 ^ 14 * M) ≤ ∫ p in rect a₁ b₁ a₂ b₂, ψ' p := by
      refine le_trans ?_ (mul_area_le_integral (c := κ ^ 3 / (4 * M)) hP.2.1 hP.2.2.2.2.1
        (hQ'.integrableOn.mono_set hP.subset) fun p hp => ?_)
      · have : s / 256 * (s / 16) ≤ (b₁ - a₁) * (b₂ - a₂) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        calc κ ^ 3 * s ^ 2 / (2 ^ 14 * M) = s / 256 * (s / 16) * (κ ^ 3 / (4 * M)) := by
              field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
      · calc κ ^ 3 / (4 * M) = κ ^ 2 / 4 * (κ / M) := by field_simp
          _ ≤ κ ^ 2 / 4 * sin (ω' p) :=
              mul_le_mul_of_nonneg_left (hQ'.sin_lower p (hP.subset hp)) (by positivity)
          _ ≤ ψ' p := hQ'.density p (hP.subset hp)
    have hmass : ∫ p in rect 0 s 0 s, ψ' p ≤ 8 := by
      have := hQ'.integral_le hs.le hL hLs
      linarith [pi_lt_d2]
    -- the number of steps
    set n := ⌊1 / (8 * h)⌋₊ with hn_def
    have hn : κ * r / 2 ^ 15 - 1 ≤ (n : ℝ) := by
      have e : 1 / (8 * h) = κ * r / 2 ^ 15 := by rw [hh_def, hs_def]; field_simp; norm_num
      have := Nat.lt_floor_add_one (1 / (8 * h))
      rw [← hn_def, e] at this
      linarith
    have hpow : exp (log 2 / 2 ^ 15 * κ * r) / 2 ≤ 2 ^ n := by
      have e : exp (log 2 / 2 ^ 15 * κ * r) / 2 = exp (log 2 * (κ * r / 2 ^ 15 - 1)) := by
        rw [mul_sub, mul_one, exp_sub, exp_log (by norm_num)]
        congr 2
        ring
      rw [e, ← rpow_natCast 2 n, rpow_def_of_pos (by norm_num)]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hlog.le)
    -- conclusion: `2ⁿ (κ s)² / 2¹⁷ ≤ M/κ`, and `(κ s)² ≥ 2²⁶`
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hfin : 2 ^ n * (κ ^ 3 * s ^ 2 / (2 ^ 14 * M)) ≤ 8 :=
      (mul_le_mul_of_nonneg_left hlow h2n.le).trans (hit.trans hmass)
    have hfin' : 2 ^ n * (κ * s) ^ 2 ≤ 2 ^ 17 * (M / κ) := by
      have e : 2 ^ n * (κ * s) ^ 2 =
          2 ^ n * (κ ^ 3 * s ^ 2 / (2 ^ 14 * M)) * (2 ^ 14 * (M / κ)) := by field_simp
      rw [e]
      calc _ ≤ 8 * (2 ^ 14 * (M / κ)) := mul_le_mul_of_nonneg_right hfin (by positivity)
        _ = 2 ^ 17 * (M / κ) := by ring
    have hsq : (2 : ℝ) ^ 17 ≤ (κ * s) ^ 2 := by
      calc (2 : ℝ) ^ 17 ≤ (2 ^ 13) ^ 2 := by norm_num
        _ ≤ (κ * s) ^ 2 := pow_le_pow_left₀ (by positivity) hκs.le 2
    have : 2 ^ 17 * 2 ^ n ≤ 2 ^ 17 * (M / κ) := by
      calc (2 : ℝ) ^ 17 * 2 ^ n = 2 ^ n * 2 ^ 17 := mul_comm _ _
        _ ≤ 2 ^ n * (κ * s) ^ 2 := mul_le_mul_of_nonneg_left hsq h2n.le
        _ ≤ _ := hfin'
    exact hpow.trans (le_of_mul_le_mul_left this (by positivity))

/-! ## The scale of the theorem -/

/-- The paper's `r = ⅛ min {R, L⁻¹}`, with `L⁻¹ = ∞` when `L = 0`. The case is explicit because
`0⁻¹ = 0` in Lean. -/
noncomputable def vcScale (R L : ℝ) : ℝ := if L = 0 then R / 8 else min R L⁻¹ / 8

lemma vcScale_pos {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) : 0 < vcScale R L := by
  unfold vcScale
  split_ifs with h
  · positivity
  · have : 0 < L⁻¹ := inv_pos.2 (lt_of_le_of_ne hL (Ne.symm h))
    have := lt_min hR this
    positivity

lemma mul_vcScale_le (R : ℝ) {L : ℝ} (hL : 0 ≤ L) : 8 * L * vcScale R L ≤ 1 := by
  unfold vcScale
  split_ifs with h
  · simp [h]
  · calc 8 * L * (min R L⁻¹ / 8) = L * min R L⁻¹ := by ring
      _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hL
      _ = 1 := mul_inv_cancel₀ h

/-- **Theorem `prop:vc-exp`, conditional on `VCSquare`**, at the paper's scale
`r = ⅛ min {R, L⁻¹}`, with `C = 2` and `c = log 2/2¹⁵`. -/
theorem vc_exp_of_square {R κ L M : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 < M)
    (hQ : ∃ ω ψ H J, VCSquare (vcScale R L / 4) κ L M ω ψ H J) :
    exp (log 2 / 2 ^ 15 * κ * vcScale R L) / 2 ≤ M / κ := by
  obtain ⟨ω, ψ, H, J, hQ⟩ := hQ
  exact vc_exp_square (vcScale_pos hR hL) hκ hL hM (mul_vcScale_le R hL) hQ

/-- **Corollary `cor:vc-subdisks` (Q-80), conditional on `VCSquare` for each eligible subdisk.**
The index type parametrizes the subdisks, with radii `ρ`, lower curvature bounds `κ`,
log-curvature gradient bounds `L`, and local peak curvatures `M_B`. Restriction monotonicity
`M_B B ≤ M` is explicit, with the global peak `M` finite. The supremum is zero for an
empty family, and boundedness above is part of the conclusion. -/
theorem vc_subdisks_of_squares {ι : Type*} {ρ κ L M_B : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hρ : ∀ B, 0 < ρ B) (hκ : ∀ B, 0 < κ B) (hL : ∀ B, 0 ≤ L B)
    (hM_B : ∀ B, 0 < M_B B) (hrestrict : ∀ B, M_B B ≤ M)
    (hQ : ∀ B, ∃ ω ψ H J, VCSquare (vcScale (ρ B) (L B) / 4) (κ B) (L B) (M_B B) ω ψ H J) :
    BddAbove (range fun B => κ B * exp (log 2 / 2 ^ 15 * κ B * vcScale (ρ B) (L B))) ∧
      (⨆ B, κ B * exp (log 2 / 2 ^ 15 * κ B * vcScale (ρ B) (L B))) / 2 ≤ M := by
  have hbound (B : ι) : κ B * exp (log 2 / 2 ^ 15 * κ B * vcScale (ρ B) (L B)) ≤ 2 * M := by
    have hB := vc_exp_of_square (hρ B) (hκ B) (hL B) (hM_B B) (hQ B)
    rw [le_div_iff₀ (hκ B)] at hB
    calc
      _ = 2 * (exp (log 2 / 2 ^ 15 * κ B * vcScale (ρ B) (L B)) / 2 * κ B) := by ring
      _ ≤ 2 * M_B B := mul_le_mul_of_nonneg_left hB (by norm_num)
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left (hrestrict B) (by norm_num)
  refine ⟨⟨2 * M, ?_⟩, ?_⟩
  · exact forall_mem_range.2 hbound
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm M 2]
    exact Real.iSup_le hbound (by positivity)

end QHTSmooth
