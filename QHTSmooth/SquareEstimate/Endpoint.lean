/-
# Endpoint averaging

Source: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at 1ec3eb3, §2, Lemma
`lem:endpoint-averaging`. The statement of `endpoint_averaging` was approved by
Shankar on 2026-12-18 (`Notes/SquareEstimate.md` §17, (S1)); frozen.

The paper averages over four endpoints independently. Here the pointwise
inequality has the form `c ≤ X(u₊,v₊) + X(u₋,v₋)`, so two successive averages
over planar sets suffice (`mul_le_integral_add_integral`).
-/
import QHTSmooth.SquareEstimate.Flux
import QHTSmooth.SquareEstimate.Increment

open Real MeasureTheory Set

namespace QHTSmooth

/-- An inclusion of sets holds almost everywhere. -/
lemma ae_le_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    (h : s ⊆ t) : s ≤ᵐ[μ] t :=
  Filter.Eventually.of_forall fun _ hx => h hx

/-- Averaging a separated inequality: if `c ≤ X p + Y q` on `U × V` and both sets
have measure `d > 0`, then `c d ≤ ∫_U X + ∫_V Y`. -/
lemma mul_le_integral_add_integral {X Y : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)} {c d : ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : 0 < d)
    (hUd : volume.real U = d) (hVd : volume.real V = d)
    (hX : IntegrableOn X U) (hY : IntegrableOn Y V)
    (h : ∀ p ∈ U, ∀ q ∈ V, c ≤ X p + Y q) :
    c * d ≤ (∫ p in U, X p) + ∫ q in V, Y q := by
  have hUf : volume U ≠ ⊤ := fun h0 => by simp [Measure.real, h0] at hUd; linarith
  have hVf : volume V ≠ ⊤ := fun h0 => by simp [Measure.real, h0] at hVd; linarith
  have h1 : ∀ q ∈ V, d * (c - Y q) ≤ ∫ p in U, X p := fun q hq => by
    have := setIntegral_mono_on (μ := volume) (f := fun _ => c - Y q)
      (integrableOn_const hUf) hX hU (fun p hp => by linarith [h p hp q hq])
    simpa [hUd] using this
  have hc : IntegrableOn (fun _ : ℝ × ℝ => c) V := integrableOn_const hVf
  have h2 := setIntegral_mono_on (μ := volume) ((hc.sub hY).const_mul d)
    (integrableOn_const hVf) hV h1
  simp only [Pi.sub_apply] at h2
  rw [integral_const_mul, integral_sub hc hY] at h2
  simp only [setIntegral_const, hVd, smul_eq_mul] at h2
  have h3 : d * (d * c - ∫ q in V, Y q) ≤ d * ∫ p in U, X p := h2
  have := le_of_mul_le_mul_left h3 hd
  linarith

/-- Two sets between the nested sets `I ⊆ O`, almost disjoint from `I` and from
each other, carry at most the mass of the shell. -/
lemma integral_add_le_shell {ρ : ℝ × ℝ → ℝ} {I O T₁ T₂ : Set (ℝ × ℝ)}
    (hO : MeasurableSet O) (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂)
    (hρ : IntegrableOn ρ O) (hρ0 : ∀ p ∈ O, 0 ≤ ρ p)
    (hIO : I ⊆ O) (h1O : T₁ ⊆ O) (h2O : T₂ ⊆ O)
    (h1 : volume (I ∩ T₁) = 0) (h2 : volume (I ∩ T₂) = 0) (h12 : volume (T₁ ∩ T₂) = 0) :
    (∫ p in T₁, ρ p) + (∫ p in T₂, ρ p) ≤ (∫ p in O, ρ p) - ∫ p in I, ρ p := by
  have e1 := setIntegral_union₀ (μ := volume) (f := ρ) (s := T₁) (t := T₂) h12
    hT₂.nullMeasurableSet (hρ.mono_set h1O) (hρ.mono_set h2O)
  have hd : AEDisjoint volume I (T₁ ∪ T₂) := by
    rw [AEDisjoint, inter_union_distrib_left]
    exact measure_union_null h1 h2
  have e2 := setIntegral_union₀ (μ := volume) (f := ρ) hd
    (hT₁.union hT₂).nullMeasurableSet (hρ.mono_set hIO) (hρ.mono_set (union_subset h1O h2O))
  have e3 := setIntegral_mono_set (μ := volume) hρ
    (ae_restrict_of_forall_mem hO hρ0)
    (ae_le_of_subset (union_subset hIO (union_subset h1O h2O)))
  linarith

/-- A vertical line is a null set. -/
lemma volume_eq_zero_of_fst {T : Set (ℝ × ℝ)} {a : ℝ} (h : ∀ p ∈ T, p.1 = a) :
    volume T = 0 := by
  refine measure_mono_null (t := ({a} : Set ℝ) ×ˢ univ) (fun p hp => ⟨h p hp, trivial⟩) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- A horizontal line is a null set. -/
lemma volume_eq_zero_of_snd {T : Set (ℝ × ℝ)} {a : ℝ} (h : ∀ p ∈ T, p.2 = a) :
    volume T = 0 := by
  refine measure_mono_null (t := (univ : Set ℝ) ×ˢ ({a} : Set ℝ)) (fun p hp => ⟨trivial, h p hp⟩) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- `∫ [F b - F a]` over a subinterval is at most `∫ |F b| + ∫ |F a|` over the interval. -/
lemma abs_edge_le {F G : ℝ → ℝ} {v₁ v₂ A B : ℝ} (hv : v₁ ≤ v₂) (hA : A ≤ v₁) (hB : v₂ ≤ B)
    (hF : ContinuousOn F (Icc A B)) (hG : ContinuousOn G (Icc A B)) :
    |∫ v in v₁..v₂, (F v - G v)| ≤ (∫ v in Icc A B, |F v|) + ∫ v in Icc A B, |G v| := by
  have iF : IntegrableOn (fun v => |F v|) (Icc A B) := hF.abs.integrableOn_Icc
  have iG : IntegrableOn (fun v => |G v|) (Icc A B) := hG.abs.integrableOn_Icc
  have hsub : Ioc v₁ v₂ ⊆ Icc A B := fun x hx => ⟨hA.trans hx.1.le, hx.2.trans hB⟩
  calc |∫ v in v₁..v₂, (F v - G v)|
      ≤ ∫ v in Ioc v₁ v₂, |F v - G v| := by
        rw [intervalIntegral.integral_of_le hv]; exact abs_integral_le_integral_abs
    _ ≤ ∫ v in Icc A B, |F v - G v| :=
        setIntegral_mono_set (hF.sub hG).abs.integrableOn_Icc
          (Filter.Eventually.of_forall fun _ => abs_nonneg _) (ae_le_of_subset hsub)
    _ ≤ ∫ v in Icc A B, (|F v| + |G v|) :=
        setIntegral_mono_on (hF.sub hG).abs.integrableOn_Icc (iF.add iG) measurableSet_Icc
          fun v _ => abs_sub _ _
    _ = _ := integral_add iF iG

/-- The integral of `g(u,v) + φ(u) + ψ(v)` over a product set, where `φ`, `ψ` are the
slice integrals of `|H|`, `|J|`. -/
lemma integral_corner {g H J : ℝ × ℝ → ℝ} {E₁ E₂ I₁ I₂ : Set ℝ} {δ₁ δ₂ : ℝ}
    (h1 : volume.real E₁ = δ₁) (h2 : volume.real E₂ = δ₂)
    (hf1 : volume E₁ ≠ ⊤) (hf2 : volume E₂ ≠ ⊤)
    (hg : IntegrableOn g (E₁ ×ˢ E₂))
    (hH : IntegrableOn H (E₁ ×ˢ I₂)) (hJ : IntegrableOn J (I₁ ×ˢ E₂)) :
    IntegrableOn (fun p : ℝ × ℝ => g p + ((∫ v in I₂, |H (p.1, v)|) + ∫ u in I₁, |J (u, p.2)|))
        (E₁ ×ˢ E₂) ∧
      ∫ p in E₁ ×ˢ E₂, (g p + ((∫ v in I₂, |H (p.1, v)|) + ∫ u in I₁, |J (u, p.2)|)) =
        (∫ p in E₁ ×ˢ E₂, g p) +
          (δ₂ * (∫ p in E₁ ×ˢ I₂, |H p|) + δ₁ * ∫ p in I₁ ×ˢ E₂, |J p|) := by
  have : IsFiniteMeasure (volume.restrict E₁) := ⟨by simpa using hf1.lt_top⟩
  have : IsFiniteMeasure (volume.restrict E₂) := ⟨by simpa using hf2.lt_top⟩
  have hH' : Integrable (fun p => |H p|) ((volume.restrict E₁).prod (volume.restrict I₂)) := by
    rw [Measure.prod_restrict]; exact hH.abs
  have hJ' : Integrable (fun p => |J p|) ((volume.restrict I₁).prod (volume.restrict E₂)) := by
    rw [Measure.prod_restrict]; exact hJ.abs
  have eH : ∫ p in E₁ ×ˢ I₂, |H p| = ∫ u in E₁, ∫ v in I₂, |H (u, v)| := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact integral_prod _ hH'
  have eJ : ∫ p in I₁ ×ˢ E₂, |J p| = ∫ v in E₂, ∫ u in I₁, |J (u, v)| := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact integral_prod_symm _ hJ'
  have iφ : Integrable (fun u => ∫ v in I₂, |H (u, v)|) (volume.restrict E₁) :=
    hH'.integral_prod_left
  have iψ : Integrable (fun v => ∫ u in I₁, |J (u, v)|) (volume.restrict E₂) :=
    hJ'.integral_prod_right
  have hr : (volume.restrict (E₁ ×ˢ E₂) : Measure (ℝ × ℝ)) =
      (volume.restrict E₁).prod (volume.restrict E₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have jφ : Integrable (fun p : ℝ × ℝ => ∫ v in I₂, |H (p.1, v)|)
      (volume.restrict (E₁ ×ˢ E₂)) := by rw [hr]; exact iφ.comp_fst _
  have jψ : Integrable (fun p : ℝ × ℝ => ∫ u in I₁, |J (u, p.2)|)
      (volume.restrict (E₁ ×ˢ E₂)) := by rw [hr]; exact iψ.comp_snd _
  have vφ : ∫ p in E₁ ×ˢ E₂, (∫ v in I₂, |H (p.1, v)|) = δ₂ * ∫ p in E₁ ×ˢ I₂, |H p| := by
    rw [hr, eH, integral_fun_fst (fun u => ∫ v in I₂, |H (u, v)|)]
    simp [h2]
  have vψ : ∫ p in E₁ ×ˢ E₂, (∫ u in I₁, |J (u, p.2)|) = δ₁ * ∫ p in I₁ ×ˢ E₂, |J p| := by
    rw [hr, eJ, integral_fun_snd (fun v => ∫ u in I₁, |J (u, v)|)]
    simp [h1]
  refine ⟨hg.add (jφ.add jψ), ?_⟩
  have e1 := integral_add hg (jφ.add jψ)
  have e2 := integral_add jφ jψ
  simp only [Pi.add_apply] at e1
  rw [e1, e2, vφ, vψ]

/-- **Lemma `lem:endpoint-averaging`** (S1): the mass of the inner rectangle is at most
`A₀/(δ₁δ₂) + B₀/δ₁ + B₀/δ₂` times the mass between the two rectangles. The hypotheses `_hSᵢ'` are the paper's and are
not used: only `Sᵢ ∩ [Aᵢ,aᵢ]` and `Sᵢ ∩ [bᵢ,Bᵢ]` enter. -/
theorem endpoint_averaging {g ρ H J : ℝ × ℝ → ℝ} {s₁ s₂ A₀ B₀ δ₁ δ₂ : ℝ} {S₁ S₂ : Set ℝ}
    {A₁ B₁ A₂ B₂ a₁ b₁ a₂ b₂ : ℝ}
    (hgc : ContinuousOn g (rect 0 s₁ 0 s₂)) (hρc : ContinuousOn ρ (rect 0 s₁ 0 s₂))
    (hHc : ContinuousOn H (rect 0 s₁ 0 s₂)) (hJc : ContinuousOn J (rect 0 s₁ 0 s₂))
    (hg0 : ∀ p ∈ rect 0 s₁ 0 s₂, 0 ≤ g p) (hρ0 : ∀ p ∈ rect 0 s₁ 0 s₂, 0 ≤ ρ p)
    (hlaw : FluxLaw g ρ H J s₁ s₂)
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) (_hS₁' : S₁ ⊆ Icc 0 s₁) (_hS₂' : S₂ ⊆ Icc 0 s₂)
    (hA₀ : 0 < A₀) (hB₀ : 0 ≤ B₀)
    (hgρ : ∀ p ∈ S₁ ×ˢ S₂, g p ≤ A₀ * ρ p)
    (hHρ : ∀ p ∈ rect 0 s₁ 0 s₂, |H p| ≤ B₀ * ρ p)
    (hJρ : ∀ p ∈ rect 0 s₁ 0 s₂, |J p| ≤ B₀ * ρ p)
    (hout : IsSubrect s₁ s₂ A₁ B₁ A₂ B₂)
    (hAa₁ : A₁ ≤ a₁) (hab₁ : a₁ ≤ b₁) (hbB₁ : b₁ ≤ B₁)
    (hAa₂ : A₂ ≤ a₂) (hab₂ : a₂ ≤ b₂) (hbB₂ : b₂ ≤ B₂)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hm₁ : volume.real (S₁ ∩ Icc A₁ a₁) = δ₁) (hp₁ : volume.real (S₁ ∩ Icc b₁ B₁) = δ₁)
    (hm₂ : volume.real (S₂ ∩ Icc A₂ a₂) = δ₂) (hp₂ : volume.real (S₂ ∩ Icc b₂ B₂) = δ₂) :
    ∫ p in rect a₁ b₁ a₂ b₂, ρ p ≤ (A₀ / (δ₁ * δ₂) + B₀ / δ₁ + B₀ / δ₂) *
      ((∫ p in rect A₁ B₁ A₂ B₂, ρ p) - ∫ p in rect a₁ b₁ a₂ b₂, ρ p) := by
  have hOQ : rect A₁ B₁ A₂ B₂ ⊆ rect 0 s₁ 0 s₂ := hout.subset
  obtain ⟨hA1, -, hB1, hA2, -, hB2⟩ := hout
  have hIO : rect a₁ b₁ a₂ b₂ ⊆ rect A₁ B₁ A₂ B₂ :=
    prod_mono (Icc_subset_Icc hAa₁ hbB₁) (Icc_subset_Icc hAa₂ hbB₂)
  have hQc : IsCompact (rect 0 s₁ 0 s₂) := isCompact_Icc.prod isCompact_Icc
  have ig : IntegrableOn g (rect 0 s₁ 0 s₂) := hgc.integrableOn_compact hQc
  have iρ : IntegrableOn ρ (rect 0 s₁ 0 s₂) := hρc.integrableOn_compact hQc
  have iH : IntegrableOn H (rect 0 s₁ 0 s₂) := hHc.integrableOn_compact hQc
  have iJ : IntegrableOn J (rect 0 s₁ 0 s₂) := hJc.integrableOn_compact hQc
  have hOm := measurableSet_rect A₁ B₁ A₂ B₂
  -- the four endpoint sets
  set M₁ := S₁ ∩ Icc A₁ a₁ with hM₁
  set P₁ := S₁ ∩ Icc b₁ B₁ with hP₁
  set M₂ := S₂ ∩ Icc A₂ a₂ with hM₂
  set P₂ := S₂ ∩ Icc b₂ B₂ with hP₂
  have mM₁ : MeasurableSet M₁ := hS₁.measurableSet.inter measurableSet_Icc
  have mP₁ : MeasurableSet P₁ := hS₁.measurableSet.inter measurableSet_Icc
  have mM₂ : MeasurableSet M₂ := hS₂.measurableSet.inter measurableSet_Icc
  have mP₂ : MeasurableSet P₂ := hS₂.measurableSet.inter measurableSet_Icc
  have fM₁ : volume M₁ ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hS₁.measure_ne_top
  have fP₁ : volume P₁ ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hS₁.measure_ne_top
  have fM₂ : volume M₂ ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hS₂.measure_ne_top
  have fP₂ : volume P₂ ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hS₂.measure_ne_top
  have sM₁ : M₁ ⊆ Icc A₁ B₁ := fun x hx => ⟨hx.2.1, hx.2.2.trans (hab₁.trans hbB₁)⟩
  have sP₁ : P₁ ⊆ Icc A₁ B₁ := fun x hx => ⟨(hAa₁.trans hab₁).trans hx.2.1, hx.2.2⟩
  have sM₂ : M₂ ⊆ Icc A₂ B₂ := fun x hx => ⟨hx.2.1, hx.2.2.trans (hab₂.trans hbB₂)⟩
  have sP₂ : P₂ ⊆ Icc A₂ B₂ := fun x hx => ⟨(hAa₂.trans hab₂).trans hx.2.1, hx.2.2⟩
  -- shell bounds for the corners and the two pairs of strips
  set D := (∫ p in rect A₁ B₁ A₂ B₂, ρ p) - ∫ p in rect a₁ b₁ a₂ b₂, ρ p with hD
  have hρO : ∀ p ∈ rect A₁ B₁ A₂ B₂, 0 ≤ ρ p := fun p hp => hρ0 p (hOQ hp)
  have shC : (∫ p in P₁ ×ˢ P₂, ρ p) + (∫ p in M₁ ×ˢ M₂, ρ p) ≤ D := by
    refine integral_add_le_shell hOm (mP₁.prod mP₂) (mM₁.prod mM₂) (iρ.mono_set hOQ) hρO hIO
      (prod_mono sP₁ sP₂) (prod_mono sM₁ sM₂)
      (volume_eq_zero_of_fst (a := b₁) ?_) (volume_eq_zero_of_fst (a := a₁) ?_)
      (volume_eq_zero_of_fst (a := a₁) ?_)
    · rintro p ⟨hp, hq⟩; exact le_antisymm hp.1.2 hq.1.2.1
    · rintro p ⟨hp, hq⟩; exact le_antisymm hq.1.2.2 hp.1.1
    · rintro p ⟨hp, hq⟩; exact le_antisymm hq.1.2.2 (hab₁.trans hp.1.2.1)
  have shV : (∫ p in P₁ ×ˢ Icc A₂ B₂, ρ p) + (∫ p in M₁ ×ˢ Icc A₂ B₂, ρ p) ≤ D := by
    refine integral_add_le_shell hOm (mP₁.prod measurableSet_Icc) (mM₁.prod measurableSet_Icc)
      (iρ.mono_set hOQ) hρO hIO (prod_mono sP₁ subset_rfl) (prod_mono sM₁ subset_rfl)
      (volume_eq_zero_of_fst (a := b₁) ?_) (volume_eq_zero_of_fst (a := a₁) ?_)
      (volume_eq_zero_of_fst (a := a₁) ?_)
    · rintro p ⟨hp, hq⟩; exact le_antisymm hp.1.2 hq.1.2.1
    · rintro p ⟨hp, hq⟩; exact le_antisymm hq.1.2.2 hp.1.1
    · rintro p ⟨hp, hq⟩; exact le_antisymm hq.1.2.2 (hab₁.trans hp.1.2.1)
  have shH : (∫ p in Icc A₁ B₁ ×ˢ P₂, ρ p) + (∫ p in Icc A₁ B₁ ×ˢ M₂, ρ p) ≤ D := by
    refine integral_add_le_shell hOm (measurableSet_Icc.prod mP₂) (measurableSet_Icc.prod mM₂)
      (iρ.mono_set hOQ) hρO hIO (prod_mono subset_rfl sP₂) (prod_mono subset_rfl sM₂)
      (volume_eq_zero_of_snd (a := b₂) ?_) (volume_eq_zero_of_snd (a := a₂) ?_)
      (volume_eq_zero_of_snd (a := a₂) ?_)
    · rintro p ⟨hp, hq⟩; exact le_antisymm hp.2.2 hq.2.2.1
    · rintro p ⟨hp, hq⟩; exact le_antisymm hq.2.2.2 hp.2.1
    · rintro p ⟨hp, hq⟩; exact le_antisymm hq.2.2.2 (hab₂.trans hp.2.2.1)
  -- domination of `g`, `|H|`, `|J|` by multiples of `ρ`
  have dom : ∀ {f : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)} {K : ℝ}, MeasurableSet T →
      T ⊆ rect A₁ B₁ A₂ B₂ → IntegrableOn f (rect 0 s₁ 0 s₂) → (∀ p ∈ T, f p ≤ K * ρ p) →
      ∫ p in T, f p ≤ K * ∫ p in T, ρ p := by
    intro f T K hT hTO hf hle
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hf.mono_set (hTO.trans hOQ))
      ((iρ.mono_set (hTO.trans hOQ)).const_mul K) hT hle
  have oQ : ∀ {T : Set (ℝ × ℝ)}, T ⊆ rect A₁ B₁ A₂ B₂ → T ⊆ rect 0 s₁ 0 s₂ :=
    fun h => h.trans hOQ
  have dg₁ := dom (f := g) (mP₁.prod mP₂) (prod_mono sP₁ sP₂) ig
    fun p hp => hgρ p ⟨hp.1.1, hp.2.1⟩
  have dg₂ := dom (f := g) (mM₁.prod mM₂) (prod_mono sM₁ sM₂) ig
    fun p hp => hgρ p ⟨hp.1.1, hp.2.1⟩
  have dH₁ := dom (f := fun p => |H p|) (mP₁.prod measurableSet_Icc)
    (prod_mono sP₁ subset_rfl) iH.abs fun p hp => hHρ p (oQ (prod_mono sP₁ subset_rfl) hp)
  have dH₂ := dom (f := fun p => |H p|) (mM₁.prod measurableSet_Icc)
    (prod_mono sM₁ subset_rfl) iH.abs fun p hp => hHρ p (oQ (prod_mono sM₁ subset_rfl) hp)
  have dJ₁ := dom (f := fun p => |J p|) (measurableSet_Icc.prod mP₂)
    (prod_mono subset_rfl sP₂) iJ.abs fun p hp => hJρ p (oQ (prod_mono subset_rfl sP₂) hp)
  have dJ₂ := dom (f := fun p => |J p|) (measurableSet_Icc.prod mM₂)
    (prod_mono subset_rfl sM₂) iJ.abs fun p hp => hJρ p (oQ (prod_mono subset_rfl sM₂) hp)
  -- the averaged functions and their integrals
  obtain ⟨iX, eX⟩ := integral_corner (g := g) (H := H) (J := J) (I₁ := Icc A₁ B₁)
    (I₂ := Icc A₂ B₂) hp₁ hp₂ fP₁ fP₂ (ig.mono_set (oQ (prod_mono sP₁ sP₂)))
    (iH.mono_set (oQ (prod_mono sP₁ subset_rfl))) (iJ.mono_set (oQ (prod_mono subset_rfl sP₂)))
  obtain ⟨iY, eY⟩ := integral_corner (g := g) (H := H) (J := J) (I₁ := Icc A₁ B₁)
    (I₂ := Icc A₂ B₂) hm₁ hm₂ fM₁ fM₂ (ig.mono_set (oQ (prod_mono sM₁ sM₂)))
    (iH.mono_set (oQ (prod_mono sM₁ subset_rfl))) (iJ.mono_set (oQ (prod_mono subset_rfl sM₂)))
  have hvol : ∀ {E F : Set ℝ}, volume.real E = δ₁ → volume.real F = δ₂ →
      volume.real (E ×ˢ F) = δ₁ * δ₂ := by
    intro E F hE hF
    rw [Measure.volume_eq_prod, measureReal_prod_prod, hE, hF]
  -- slices of `H`, `J` are continuous
  have cH : ∀ u ∈ Icc A₁ B₁, ContinuousOn (fun v => H (u, v)) (Icc A₂ B₂) := fun u hu =>
    hHc.comp (by fun_prop) fun v hv => hOQ ⟨hu, hv⟩
  have cJ : ∀ v ∈ Icc A₂ B₂, ContinuousOn (fun u => J (u, v)) (Icc A₁ B₁) := fun v hv =>
    hJc.comp (by fun_prop) fun u hu => hOQ ⟨hu, hv⟩
  -- the pointwise inequality `(eq:endpoint-fixed-mass)`, averaged over the endpoints
  have key := mul_le_integral_add_integral (c := ∫ p in rect a₁ b₁ a₂ b₂, ρ p)
    (mP₁.prod mP₂) (mM₁.prod mM₂) (mul_pos hδ₁ hδ₂) (hvol hp₁ hp₂) (hvol hm₁ hm₂) iX iY (by
      rintro ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩
      simp only at hu₂ hv₂ hu₁ hv₁ ⊢
      have hu : u₁ ≤ u₂ := hu₁.2.2.trans (hab₁.trans hu₂.2.1)
      have hv : v₁ ≤ v₂ := hv₁.2.2.trans (hab₂.trans hv₂.2.1)
      have hP : IsSubrect s₁ s₂ u₁ u₂ v₁ v₂ :=
        ⟨hA1.trans hu₁.2.1, hu, hu₂.2.2.trans hB1, hA2.trans hv₁.2.1, hv, hv₂.2.2.trans hB2⟩
      have l := hlaw _ _ _ _ hP
      have m : ∫ p in rect a₁ b₁ a₂ b₂, ρ p ≤ ∫ p in rect u₁ u₂ v₁ v₂, ρ p :=
        setIntegral_mono_set (iρ.mono_set hP.subset)
          (ae_restrict_of_forall_mem (measurableSet_rect _ _ _ _)
            fun p hp => hρ0 p (hP.subset hp))
          (ae_le_of_subset (prod_mono (Icc_subset_Icc hu₁.2.2 hu₂.2.1)
            (Icc_subset_Icc hv₁.2.2 hv₂.2.1)))
      have eH := abs_edge_le hv hv₁.2.1 hv₂.2.2 (cH u₂ (sP₁ hu₂)) (cH u₁ (sM₁ hu₁))
      have eJ := abs_edge_le hu hu₁.2.1 hu₂.2.2 (cJ v₂ (sP₂ hv₂)) (cJ v₁ (sM₂ hv₁))
      have g1 : 0 ≤ g (u₁, v₂) := hg0 _ (hOQ ⟨sM₁ hu₁, sP₂ hv₂⟩)
      have g2 : 0 ≤ g (u₂, v₁) := hg0 _ (hOQ ⟨sP₁ hu₂, sM₂ hv₁⟩)
      have nH := neg_abs_le (∫ v in v₁..v₂, (H (u₂, v) - H (u₁, v)))
      have nJ := neg_abs_le (∫ u in u₁..u₂, (J (u, v₂) - J (u, v₁)))
      unfold flux incr at l
      linarith)
  rw [eX, eY] at key
  -- collect the bounds and divide by `δ₁ δ₂`
  have c1 := mul_le_mul_of_nonneg_left shC hA₀.le
  have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left shV hB₀) hδ₂.le
  have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left shH hB₀) hδ₁.le
  have d1 := mul_le_mul_of_nonneg_left (add_le_add dH₁ dH₂) hδ₂.le
  have d2 := mul_le_mul_of_nonneg_left (add_le_add dJ₁ dJ₂) hδ₁.le
  have fin : (∫ p in rect a₁ b₁ a₂ b₂, ρ p) * (δ₁ * δ₂) ≤ (A₀ + δ₂ * B₀ + δ₁ * B₀) * D := by
    linarith
  have e : (A₀ / (δ₁ * δ₂) + B₀ / δ₁ + B₀ / δ₂) * D =
      (A₀ + δ₂ * B₀ + δ₁ * B₀) * D / (δ₁ * δ₂) := by
    field_simp
  rw [e, le_div_iff₀ (mul_pos hδ₁ hδ₂)]
  exact fin

end QHTSmooth
