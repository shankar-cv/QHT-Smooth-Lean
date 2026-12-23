/-
# `(eq:compressed-sine)` (c177b85): proof of `CompressionStmt`

Alternate route: the paper replaced this argument by endpoint averaging at 34fa01a; Lean keeps it.

The paper (c177b85) compresses `g` along the quantile maps and checks the weak inequality via an
a.e. chain rule for `ψ ∘ P_i` and a summation by parts. This proof takes a different route that
needs neither (PLAN D-2, decided 2026-12-17):

1. **Transfer of the law.** Extend the quantile `q_i` monotonically to `Q_i : ℝ → S_i`
   (`qext`) and put `f = g ∘ (Q₁,Q₂)`. For a box `B ⊆ [0,m₁] × [0,m₂]` with image box
   `B_Q = [Q₁σ₁,Q₁σ₂] × [Q₂τ₁,Q₂τ₂]`,
   `Δ_B f = Δ_{B_Q} g ≥ w₀ ∫_{B_Q} sin g ≥ w₀ ∫_{B_Q ∩ S₁×S₂} sin g ≥ w₀ ∫_B sin f`.
   The middle step uses `sin g ≥ 0` (`g ∈ [ε, π-ε]`); the last uses the quantile pushforward
   (`map_quantile`, in both coordinates) and `B ⊆ (Q₁,Q₂)⁻¹ B_Q` (monotonicity).
2. **The law implies the weak inequality** for the bounded measurable `f`
   (`weakMixedIneq_of_oneSidedLaw`, `DiffQuot.lean`).
-/
import QHTSmooth.SquareEstimate.Steps
import QHTSmooth.SquareEstimate.Quantile
import QHTSmooth.SquareEstimate.DiffQuot

open Real MeasureTheory Set Filter Topology

namespace QHTSmooth

section Qext

variable {S : Set ℝ} {s : ℝ}

/-- For closed `S`, `q(t) ∈ S` when `0 < t ≤ |S|`. -/
lemma quantile_mem_set (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hSc : IsClosed S) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ volume.real S) : quantile S s t ∈ S := by
  obtain ⟨⟨hq0, _⟩, hPq⟩ := quantile_mem hS hs ht
  set q := quantile S s t with hqdef
  by_contra hqS
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSc.isOpen_compl q hqS
  have hq_pos : 0 < q := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, cumul_zero] at hPq; linarith
  set y := max 0 (q - δ / 2) with hydef
  have hyq : y < q := max_lt hq_pos (by linarith)
  have hPy : cumul S q ≤ cumul S y := by
    unfold cumul
    refine measureReal_mono (fun z hz => ⟨hz.1, hz.2.1, ?_⟩) (volume_inter_Icc_ne_top S 0 y)
    by_contra hzy
    rw [not_le] at hzy
    refine hball ?_ hz.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (q - δ / 2), hz.2.2]
  have := (quantile_le_iff hS hs ht0 ht y).mpr (hPq.trans hPy)
  linarith

/-- The quantile extended monotonically to `ℝ`: `inf S` left of `0`, `q(|S|)` right of `|S|`. -/
noncomputable def qext (S : Set ℝ) (s t : ℝ) : ℝ :=
  if t ≤ 0 then sInf S else quantile S s (min t (volume.real S))

variable (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hSk : IsCompact S) (hm : 0 < volume.real S)
include hS hs hSk hm

lemma qext_mem (t : ℝ) : qext S s t ∈ S := by
  unfold qext
  split_ifs with ht
  · have hne : S.Nonempty := nonempty_of_measure_ne_zero (μ := volume) fun h0 => by
      simp [measureReal_def, h0] at hm
    exact hSk.sInf_mem hne
  · exact quantile_mem_set hS hs hSk.isClosed (lt_min (not_le.mp ht) hm) (min_le_right _ _)

lemma qext_mem_Icc (t : ℝ) : qext S s t ∈ Icc 0 s := hS (qext_mem hS hs hSk hm t)

lemma monotone_qext : Monotone (qext S s) := by
  intro t t' htt'
  by_cases ht' : t' ≤ 0
  · have ht : t ≤ 0 := htt'.trans ht'
    simp only [qext, ht, ht', ↓reduceIte, le_refl]
  by_cases ht : t ≤ 0
  · have := qext_mem hS hs hSk hm t'
    simp only [qext, ht, ↓reduceIte]
    exact csInf_le hSk.bddBelow this
  · simp only [qext, ht, ht', ↓reduceIte]
    exact csInf_le_csInf quantile_set_bddBelow (quantile_set_nonempty hS hs (min_le_right _ _))
      fun x hx => ⟨hx.1, (min_le_min_right _ htt').trans hx.2⟩

omit hSk hm in
lemma map_qext :
    Measure.map (qext S s) (volume.restrict (Ioo 0 (volume S).toReal)) = volume.restrict S := by
  have hae : qext S s =ᵐ[volume.restrict (Ioo 0 (volume S).toReal)] quantile S s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht2 : t ≤ volume.real S := ht.2.le
    simp only [qext, not_le.mpr ht.1, ↓reduceIte, min_eq_left ht2]
  rw [Measure.map_congr hae]
  exact map_quantile hS hs

end Qext

lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by
  rw [ae_iff]; simp

/-- **`(eq:compressed-sine)` (c177b85)**, proved: the compressed angle satisfies the weak
inequality. -/
theorem compression_proof : CompressionStmt := by
  intro s₁ s₂ w₀ ε g S₁ S₂ hs₁ hs₂ hw₀ hε _ hg hA hL hK₁ hK₂ hS₁ hS₂ hm₁ hm₂ hθ
  set m₁ := (volume S₁).toReal with hm₁def
  set m₂ := (volume S₂).toReal with hm₂def
  have hm₁' : 0 < volume.real S₁ := hm₁
  have hm₂' : 0 < volume.real S₂ := hm₂
  set Q₁ := qext S₁ s₁ with hQ₁def
  set Q₂ := qext S₂ s₂ with hQ₂def
  have hQ₁mono := monotone_qext hS₁ hs₁.le hK₁ hm₁'
  have hQ₂mono := monotone_qext hS₂ hs₂.le hK₂ hm₂'
  have hQ₁m : Measurable Q₁ := hQ₁mono.measurable
  have hQ₂m : Measurable Q₂ := hQ₂mono.measurable
  have hQ₁I := qext_mem_Icc hS₁ hs₁.le hK₁ hm₁'
  have hQ₂I := qext_mem_Icc hS₂ hs₂.le hK₂ hm₂'
  -- `g` extended continuously to the plane by clamping to the rectangle
  set cl : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min s₁ p.1), max 0 (min s₂ p.2)) with hcldef
  have hcl_mem : ∀ p, cl p ∈ rect 0 s₁ 0 s₂ := fun p =>
    ⟨⟨le_max_left _ _, max_le hs₁.le (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hs₂.le (min_le_left _ _)⟩⟩
  have hcl_id : ∀ p ∈ rect 0 s₁ 0 s₂, cl p = p := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    simp only [hcldef, min_eq_right hx1, max_eq_right hx0, min_eq_right hy1, max_eq_right hy0]
  set G : ℝ × ℝ → ℝ := g ∘ cl with hGdef
  have hGc : Continuous G := hg.comp_continuous (by rw [hcldef]; fun_prop) hcl_mem
  have hGA : ∀ p, ε ≤ G p ∧ G p ≤ π - ε := fun p => hA _ (hcl_mem p)
  have hGg : ∀ p ∈ rect 0 s₁ 0 s₂, G p = g p := fun p hp => by
    simp only [hGdef, Function.comp, hcl_id p hp]
  set F : ℝ × ℝ → ℝ := fun p => sin (G p) with hFdef
  have hFc : Continuous F := continuous_sin.comp hGc
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    sin_nonneg_of_nonneg_of_le_pi (by linarith [(hGA p).1]) (by linarith [(hGA p).2])
  -- the compressed angle
  set f : ℝ × ℝ → ℝ := fun p => G (Q₁ p.1, Q₂ p.2) with hfdef
  have hQrect : ∀ p : ℝ × ℝ, (Q₁ p.1, Q₂ p.2) ∈ rect 0 s₁ 0 s₂ := fun p => ⟨hQ₁I _, hQ₂I _⟩
  have hfg : ∀ p, f p = g (Q₁ p.1, Q₂ p.2) := fun p => hGg _ (hQrect p)
  have hPm : Measurable (Prod.map Q₁ Q₂) := hQ₁m.prodMap hQ₂m
  have hfm : Measurable f := hGc.measurable.comp hPm
  have hfA : ∀ p, ε ≤ f p ∧ f p ≤ π - ε := fun p => hGA _
  refine ⟨f, hfm, fun p _ => ⟨(hfA p).1, ?_⟩, ?_⟩
  · rw [hfg]
    exact hθ _ (qext_mem hS₁ hs₁.le hK₁ hm₁' _) _ (qext_mem hS₂ hs₂.le hK₂ hm₂' _)
  refine weakMixedIneq_of_oneSidedLaw (C := π) hfm
    (fun p => abs_le.mpr ⟨by linarith [(hfA p).1], by linarith [(hfA p).2]⟩) ?_
  -- the one-sided law for `f`
  intro σ₁ σ₂ τ₁ τ₂ hsub
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsub
  have hsubQ : IsSubrect s₁ s₂ (Q₁ σ₁) (Q₁ σ₂) (Q₂ τ₁) (Q₂ τ₂) :=
    ⟨(hQ₁I _).1, hQ₁mono h2, (hQ₁I _).2, (hQ₂I _).1, hQ₂mono h5, (hQ₂I _).2⟩
  have hincr : incr f σ₁ σ₂ τ₁ τ₂ = incr g (Q₁ σ₁) (Q₁ σ₂) (Q₂ τ₁) (Q₂ τ₂) := by
    simp only [incr, hfg]
  rw [hincr]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw₀.le) (hL _ _ _ _ hsubQ)
  -- `∫_B sin f ≤ ∫_{B_Q} sin g`
  set BQ := rect (Q₁ σ₁) (Q₁ σ₂) (Q₂ τ₁) (Q₂ τ₂) with hBQdef
  set U : Set (ℝ × ℝ) := Ioo 0 m₁ ×ˢ Ioo 0 m₂ with hUdef
  have hUf : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top (IsCompact.measure_lt_top (μ := volume)
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 m₁ ×ˢ Icc 0 m₂))).ne (measure_mono ?_)
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hpre : MeasurableSet (Prod.map Q₁ Q₂ ⁻¹' BQ) := hPm measurableSet_rect
  have hmap : (volume : Measure (ℝ × ℝ)).restrict (S₁ ×ˢ S₂) =
      Measure.map (Prod.map Q₁ Q₂) ((volume : Measure (ℝ × ℝ)).restrict U) := by
    rw [hUdef, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      ← map_qext hS₁ hs₁.le, ← map_qext hS₂ hs₂.le,
      Measure.map_prod_map _ _ hQ₁m hQ₂m]
  have hsinf : Measurable fun p => sin (f p) := Real.measurable_sin.comp hfm
  calc ∫ p in rect σ₁ σ₂ τ₁ τ₂, sin (f p)
      ≤ ∫ p in Prod.map Q₁ Q₂ ⁻¹' BQ ∩ U, sin (f p) := by
        refine setIntegral_mono_set ?_ (ae_of_all _ fun p => hF0 _) ?_
        · exact Measure.integrableOn_of_bounded (M := 1)
            (ne_top_of_le_ne_top hUf (measure_mono inter_subset_right))
            hsinf.aestronglyMeasurable (ae_of_all _ fun p => by
              simpa [Real.norm_eq_abs] using abs_sin_le_one (f p))
        · have e1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ))).ae (ae_ne_real 0)
          have e2 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ))).ae (ae_ne_real m₁)
          have e3 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ))).ae (ae_ne_real 0)
          have e4 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ))).ae (ae_ne_real m₂)
          rw [Measure.volume_eq_prod]
          filter_upwards [e1, e2, e3, e4] with p hp1 hp2 hp3 hp4
          intro hpB
          obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hpB
          refine ⟨⟨⟨hQ₁mono hx1, hQ₁mono hx2⟩, ⟨hQ₂mono hy1, hQ₂mono hy2⟩⟩, ?_, ?_⟩
          · exact ⟨lt_of_le_of_ne (h1.trans hx1) (Ne.symm hp1),
              lt_of_le_of_ne (hx2.trans h3) hp2⟩
          · exact ⟨lt_of_le_of_ne (h4.trans hy1) (Ne.symm hp3),
              lt_of_le_of_ne (hy2.trans h6) hp4⟩
    _ = ∫ p in Prod.map Q₁ Q₂ ⁻¹' BQ, F (Prod.map Q₁ Q₂ p) ∂(volume.restrict U) := by
        rw [Measure.restrict_restrict hpre]; rfl
    _ = ∫ y in BQ, F y ∂(Measure.map (Prod.map Q₁ Q₂) (volume.restrict U)) :=
        (setIntegral_map measurableSet_rect hFc.aestronglyMeasurable hPm.aemeasurable).symm
    _ = ∫ y in BQ ∩ S₁ ×ˢ S₂, F y := by
        rw [← hmap, Measure.restrict_restrict measurableSet_rect]
    _ ≤ ∫ y in BQ, F y :=
        setIntegral_mono_set (hFc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)) (ae_of_all _ hF0) (ae_of_all _ fun y hy => hy.1)
    _ = ∫ y in BQ, sin (g y) := by
        refine setIntegral_congr_fun measurableSet_rect fun y hy => ?_
        have hyR : y ∈ rect 0 s₁ 0 s₂ :=
          ⟨⟨(hQ₁I _).1.trans hy.1.1, hy.1.2.trans (hQ₁I _).2⟩,
            ⟨(hQ₂I _).1.trans hy.2.1, hy.2.2.trans (hQ₂I _).2⟩⟩
        simp only [hFdef, hGg y hyR]

end QHTSmooth
