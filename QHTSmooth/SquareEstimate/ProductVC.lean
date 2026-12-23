/-
# The product selection with a signed flux ((T2), P-10, first half)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at facee23, proof of Theorem `prop:vc-exp`,
paragraph "A product set". The paper's square `[-r₁, r₁]²` is translated to `[0, s]²`, so
`s = 2 r₁ = r/4` and the paper's `8 L r ≤ 1` reads `32 L s ≤ 1`.

`VCSquare` is a **named background hypothesis** (`AGENTS.md` §1.1), not an axiom. Its statement was
approved in `Notes/SquareEstimate.md` §17 (T2); frozen.

1. **Flux.** `|𝓕(P)| ≤ 4 L s ≤ 1/8` for every subrectangle `P` (`VCSquare.abs_flux_le`).
2. **Increments.** Since `ψ ≥ 0`, every increment of `ω` is at least `-1/8`
   (`VCSquare.neg_le_incr`).
3. **Selection.** The general lemma `productSelection_of_incr_ge` (`Product.lean`, the paper's
   `lem:product`) applies with `η = 1/8`, `N = 16`, because `π/8 + 3/8 < π/4`.
4. **Reflection.** If the lemma returns the reflected supplement, the data are `(π - ω, ψ, H, -J)`
   at `(u, s - v)` (`VCSquare.reflect`).

`VCSquare.integral_le` (`∫_Q ψ ≤ 2π + 1/8`) is not used for the selection; `VCExp.lean` uses it.
-/
import QHTSmooth.SquareEstimate.Product
import QHTSmooth.SquareEstimate.Endpoint

open Real MeasureTheory Set

namespace QHTSmooth

/-- Background (`lem:vc-square`, `(eq:vc-signed-rectangle)`, `(eq:vc-flux-pointwise)`,
`(eq:vc-sin)`; not proved in Lean): the data on the characteristic square `Q = [0,s]²` of an
immersion with `K = -k²`, `k ≥ κ`. Here `ω` is the angle, `ψ = k² A B sin ω` the density, `(H, J)`
the flux; `L` bounds the logarithmic gradient of `k`, and `M` bounds the shape norm. That reading is
not part of the Lean statement. -/
structure VCSquare (s κ L M : ℝ) (ω ψ H J : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn ω (rect 0 s 0 s) ∧ ContinuousOn ψ (rect 0 s 0 s) ∧
    ContinuousOn H (rect 0 s 0 s) ∧ ContinuousOn J (rect 0 s 0 s)
  angle : ∀ p ∈ rect 0 s 0 s, 0 < ω p ∧ ω p < π
  law : ∀ u₁ u₂ v₁ v₂, IsSubrect s s u₁ u₂ v₁ v₂ →
    incr ω u₁ u₂ v₁ v₂ = (∫ p in rect u₁ u₂ v₁ v₂, ψ p) + flux H J u₁ u₂ v₁ v₂
  flux_abs : ∀ p ∈ rect 0 s 0 s, |H p| ≤ L ∧ |J p| ≤ L
  flux_rel : ∀ p ∈ rect 0 s 0 s, |H p| ≤ L / κ ^ 2 * ψ p ∧ |J p| ≤ L / κ ^ 2 * ψ p
  density : ∀ p ∈ rect 0 s 0 s, κ ^ 2 / 4 * sin (ω p) ≤ ψ p
  sin_lower : ∀ p ∈ rect 0 s 0 s, κ / M ≤ sin (ω p)

namespace VCSquare

variable {s κ L M : ℝ} {ω ψ H J : ℝ × ℝ → ℝ}

/-! ## The flux, the density and the total mass -/

lemma density_nonneg (hQ : VCSquare s κ L M ω ψ H J) {p : ℝ × ℝ} (hp : p ∈ rect 0 s 0 s) :
    0 ≤ ψ p := by
  have h1 := sin_pos_of_pos_of_lt_pi (hQ.angle p hp).1 (hQ.angle p hp).2
  exact le_trans (by positivity) (hQ.density p hp)

lemma integrableOn (hQ : VCSquare s κ L M ω ψ H J) : IntegrableOn ψ (rect 0 s 0 s) :=
  hQ.cont.2.1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma integral_nonneg (hQ : VCSquare s κ L M ω ψ H J) {u₁ u₂ v₁ v₂ : ℝ}
    (hP : IsSubrect s s u₁ u₂ v₁ v₂) : 0 ≤ ∫ p in rect u₁ u₂ v₁ v₂, ψ p :=
  setIntegral_nonneg (measurableSet_rect _ _ _ _) fun _ hp => hQ.density_nonneg (hP.subset hp)

/-- **Perimeter flux bound**: `|𝓕(P)| ≤ 4 L s` for every subrectangle `P`. -/
lemma abs_flux_le_perimeter (hQ : VCSquare s κ L M ω ψ H J) (hL : 0 ≤ L)
    {u₁ u₂ v₁ v₂ : ℝ} (hP : IsSubrect s s u₁ u₂ v₁ v₂) : |flux H J u₁ u₂ v₁ v₂| ≤ 4 * L * s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
  have e1 : ‖∫ v in v₁..v₂, (H (u₂, v) - H (u₁, v))‖ ≤ 2 * L * |v₂ - v₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le h5] at hv
    have a := (hQ.flux_abs (u₂, v) ⟨⟨h1.trans h2, h3⟩, h4.trans hv.1.le, hv.2.trans h6⟩).1
    have b := (hQ.flux_abs (u₁, v) ⟨⟨h1, h2.trans h3⟩, h4.trans hv.1.le, hv.2.trans h6⟩).1
    rw [norm_eq_abs]
    linarith [abs_sub (H (u₂, v)) (H (u₁, v))]
  have e2 : ‖∫ u in u₁..u₂, (J (u, v₂) - J (u, v₁))‖ ≤ 2 * L * |u₂ - u₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le h2] at hu
    have a := (hQ.flux_abs (u, v₂) ⟨⟨h1.trans hu.1.le, hu.2.trans h3⟩, h4.trans h5, h6⟩).2
    have b := (hQ.flux_abs (u, v₁) ⟨⟨h1.trans hu.1.le, hu.2.trans h3⟩, h4, h5.trans h6⟩).2
    rw [norm_eq_abs]
    linarith [abs_sub (J (u, v₂)) (J (u, v₁))]
  rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h5)] at e1
  rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h2)] at e2
  have m1 : 2 * L * (v₂ - v₁) ≤ 2 * L * s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m2 : 2 * L * (u₂ - u₁) ≤ 2 * L * s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have := abs_add_le (∫ v in v₁..v₂, (H (u₂, v) - H (u₁, v)))
    (∫ u in u₁..u₂, (J (u, v₂) - J (u, v₁)))
  unfold flux
  linarith

/-- **Flux bound**: `|𝓕(P)| ≤ 1/8` for every subrectangle `P`, when `32 L s ≤ 1`. -/
lemma abs_flux_le (hQ : VCSquare s κ L M ω ψ H J) (hL : 0 ≤ L) (hLs : 32 * L * s ≤ 1)
    {u₁ u₂ v₁ v₂ : ℝ} (hP : IsSubrect s s u₁ u₂ v₁ v₂) : |flux H J u₁ u₂ v₁ v₂| ≤ 1 / 8 := by
  linarith [hQ.abs_flux_le_perimeter hL hP]

/-- **Mass bound from the perimeter**: `∫_Q ψ ≤ 2π + 4 L s`. -/
lemma integral_le_perimeter (hQ : VCSquare s κ L M ω ψ H J) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    ∫ p in rect 0 s 0 s, ψ p ≤ 2 * π + 4 * L * s := by
  have hP : IsSubrect s s 0 s 0 s := ⟨le_rfl, hs, le_rfl, le_rfl, hs, le_rfl⟩
  have h := hQ.law _ _ _ _ hP
  have hf := (abs_le.1 (hQ.abs_flux_le_perimeter hL hP)).1
  have a := (hQ.angle (s, s) ⟨⟨hs, le_rfl⟩, ⟨hs, le_rfl⟩⟩).2
  have b := (hQ.angle (0, s) ⟨⟨le_rfl, hs⟩, ⟨hs, le_rfl⟩⟩).1
  have c := (hQ.angle (s, 0) ⟨⟨hs, le_rfl⟩, ⟨le_rfl, hs⟩⟩).1
  have d := (hQ.angle (0, 0) ⟨⟨le_rfl, hs⟩, ⟨le_rfl, hs⟩⟩).2
  unfold incr at h
  linarith

/-- **Mass bound**: `∫_Q ψ ≤ 2π + 1/8`. -/
lemma integral_le (hQ : VCSquare s κ L M ω ψ H J) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hLs : 32 * L * s ≤ 1) : ∫ p in rect 0 s 0 s, ψ p ≤ 2 * π + 1 / 8 := by
  linarith [hQ.integral_le_perimeter hs hL]

/-- **Lower bound on increments**: `Δ_P ω ≥ -1/8` for every subrectangle `P`, since `∫_P ψ ≥ 0`. -/
lemma neg_le_incr (hQ : VCSquare s κ L M ω ψ H J) (hL : 0 ≤ L) (hLs : 32 * L * s ≤ 1)
    {u₁ u₂ v₁ v₂ : ℝ} (hP : IsSubrect s s u₁ u₂ v₁ v₂) : -(1 / 8) ≤ incr ω u₁ u₂ v₁ v₂ := by
  rw [hQ.law _ _ _ _ hP]
  linarith [hQ.integral_nonneg hP, (abs_le.1 (hQ.abs_flux_le hL hLs hP)).1]

/-! ## Reflection -/

/-- The flux of `(H, -J)` at `(u, s - v)` is the flux of `(H, J)` through the mirror image. -/
lemma _root_.QHTSmooth.flux_reflV (H J : ℝ × ℝ → ℝ) (s u₁ u₂ v₁ v₂ : ℝ) :
    flux (fun p => H (reflV s p)) (fun p => -J (reflV s p)) u₁ u₂ v₁ v₂ =
      flux H J u₁ u₂ (s - v₂) (s - v₁) := by
  simp only [flux, reflV]
  congr 1
  · exact intervalIntegral.integral_comp_sub_left (fun v => H (u₂, v) - H (u₁, v)) s
  · exact intervalIntegral.integral_congr fun u _ => by ring

/-- **Reflection**: `(ω, ψ, H, J) ↦ (π - ω, ψ, H, -J)` at `(u, s - v)` preserves `VCSquare`. -/
lemma reflect (hQ : VCSquare s κ L M ω ψ H J) :
    VCSquare s κ L M (reflSupp ω s) (fun p => ψ (reflV s p)) (fun p => H (reflV s p))
      (fun p => -J (reflV s p)) := by
  have hm : ∀ p ∈ rect 0 s 0 s, reflV s p ∈ rect 0 s 0 s := fun p hp => reflV_mem_rect hp
  have hc : ∀ {G : ℝ × ℝ → ℝ}, ContinuousOn G (rect 0 s 0 s) →
      ContinuousOn (fun p => G (reflV s p)) (rect 0 s 0 s) := fun hG =>
    hG.comp (continuous_reflV s).continuousOn hm
  refine ⟨⟨continuousOn_reflSupp hQ.cont.1, hc hQ.cont.2.1, hc hQ.cont.2.2.1,
    (hc hQ.cont.2.2.2).neg⟩, fun p hp => ?_, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := hQ.angle _ (hm p hp)
    simp only [reflSupp]
    constructor <;> linarith
  · rintro u₁ u₂ v₁ v₂ ⟨h1, h2, h3, h4, h5, h6⟩
    rw [incr_reflSupp, flux_reflV, setIntegral_rect_reflV s ψ]
    exact hQ.law _ _ _ _ ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩
  · simpa only [abs_neg] using hQ.flux_abs _ (hm p hp)
  · simpa only [abs_neg] using hQ.flux_rel _ (hm p hp)
  · simpa only [reflSupp, sin_pi_sub] using hQ.density _ (hm p hp)
  · simpa only [reflSupp, sin_pi_sub] using hQ.sin_lower _ (hm p hp)

end VCSquare

/-! ## Assembly -/

/-- **Product selection with a signed flux** (proof of `prop:vc-exp`, "A product set"). After at
most one reflection, `ω ≤ θ = 3π/4` on a product of compact sets with `|S₁| ≥ s/128` and
`|S₂| ≥ s/8`. In the paper's notation `s = 2 r₁`, so these are `r₁/64` and `r₁/4`. -/
theorem productSelectionVC {s κ L M : ℝ} {ω ψ H J : ℝ × ℝ → ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hLs : 32 * L * s ≤ 1) (hQ : VCSquare s κ L M ω ψ H J) :
    ∃ (ω' ψ' H' J' : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ), VCSquare s κ L M ω' ψ' H' J' ∧
      IsCompact S₁ ∧ IsCompact S₂ ∧ S₁ ⊆ Icc 0 s ∧ S₂ ⊆ Icc 0 s ∧
      s / 128 ≤ volume.real S₁ ∧ s / 8 ≤ volume.real S₂ ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, ω' (u, v) ≤ theta := by
  obtain ⟨g, S₁, S₂, hg, hS₁, hS₂, hS₁', hS₂', hm₁, hm₂, hθ⟩ :=
    productSelection_of_incr_ge (η := 1 / 8) (N := 16) hs hs (by norm_num) (by norm_num)
      (by push_cast; linarith [pi_gt_three]) hQ.cont.1
      (fun p hp => ⟨(hQ.angle p hp).1.le, (hQ.angle p hp).2.le⟩)
      fun _ _ _ _ hP => hQ.neg_le_incr hL hLs hP
  have hm₁' : s / 128 ≤ volume.real S₁ := by
    convert hm₁ using 2
    norm_num
  rcases hg with rfl | rfl
  · exact ⟨_, _, _, _, S₁, S₂, hQ, hS₁, hS₂, hS₁', hS₂', hm₁', hm₂, hθ⟩
  · exact ⟨_, _, _, _, S₁, S₂, hQ.reflect, hS₁, hS₂, hS₁', hS₂', hm₁', hm₂, hθ⟩

end QHTSmooth
