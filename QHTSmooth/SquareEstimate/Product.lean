/-
# Selecting a product set (Lemma `lem:product`)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at facee23, `lem:product` (the general lemma) and the
first paragraph of the proof of `thm:one-sided`; `lem:sg-changes` is cited from c177b85.

`productSelection_of_incr_ge` is the paper's lemma, translated to `[0,s₁] × [0,s₂]`. It assumes that
`ω` is continuous with values in `[0,π]`, that every increment is at least `-η`, and that
`2π/N + 3η ≤ π/4`. Both estimates use it: `productSelection` is the case `η = 0`, `N = 8`, and
`productSelectionVC` (`ProductVC.lean`) is the case `η = 1/8`, `N = 16`.

1. **Strip.** The increments of `N` strips of equal width sum to the full increment, which is `≤ 2π`;
   so one strip `[u₀, u₀ + s₁/N] × [0,s₂]` has increment `≤ 2π/N` (`exists_strip`).
2. **Level sets.** `u ↦ ω(u,0)` on the strip base and `v ↦ ω(u₀,v)` on `[0,s₂]` take values in
   `[0,π]`. Cut `[0,π]` into eight closed intervals of length `π/8`; one preimage has at least an
   eighth of the domain's measure (`exists_large_level_set`). The preimages are compact.
3. **Oscillation.** On `S₁ × S₂`, `ω = ω(u,0) + ω(u₀,v) − ω(u₀,0) + R` with `-η ≤ R ≤ 2π/N + 2η`
   (`edge_decomposition`, `remainder_bounds_of_incr_ge`), so `ω` lies in an interval `[a, a + π/2]`.
4. **Reflection.** If `a ≤ π/4` take `g = ω`. Otherwise take
   `g(u,v) = π − ω(u, s₂ − v)` and reflect `S₂`. For `productSelection`, Lemma `lem:sg-changes`
   (c177b85) (reflection half, `oneSidedLaw_reflSupp`) gives the law for `g`.
-/
import QHTSmooth.SquareEstimate.Steps

open Real MeasureTheory Set

namespace QHTSmooth

/-! ## Lemma `lem:sg-changes` (c177b85), reflection half -/

/-- The reflection `(u,v) ↦ (u, s₂ − v)`. -/
def reflV (s₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, s₂ - p.2)

/-- The reflected supplementary angle `(u,v) ↦ π − ω(u, s₂ − v)`. -/
noncomputable def reflSupp (ω : ℝ × ℝ → ℝ) (s₂ : ℝ) (p : ℝ × ℝ) : ℝ := π - ω (reflV s₂ p)

lemma measurePreserving_reflV (s₂ : ℝ) : MeasurePreserving (reflV s₂) volume volume := by
  have h : reflV s₂ = Prod.map id (fun v : ℝ => s₂ - v) := rfl
  rw [h, Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume s₂)

lemma measurableEmbedding_reflV (s₂ : ℝ) : MeasurableEmbedding (reflV s₂) :=
  (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft s₂)).measurableEmbedding

lemma continuous_reflV (s₂ : ℝ) : Continuous (reflV s₂) :=
  continuous_fst.prodMk (continuous_const.sub continuous_snd)

/-- The reflection maps the rectangle `[0,s₁] × [0,s₂]` to itself. -/
lemma reflV_mem_rect {s₁ s₂ : ℝ} {p : ℝ × ℝ} (hp : p ∈ rect 0 s₁ 0 s₂) :
    reflV s₂ p ∈ rect 0 s₁ 0 s₂ := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  exact ⟨⟨h1, h2⟩, ⟨by simp only [reflV]; linarith, by simp only [reflV]; linarith⟩⟩

lemma preimage_rect_reflV (s₂ u₁ u₂ v₁ v₂ : ℝ) :
    reflV s₂ ⁻¹' rect u₁ u₂ (s₂ - v₂) (s₂ - v₁) = rect u₁ u₂ v₁ v₂ := by
  ext ⟨x, y⟩
  simp only [reflV, rect, mem_preimage, mem_prod, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-- Change of variables under the reflection. No integrability is needed. -/
lemma setIntegral_rect_reflV (s₂ : ℝ) (G : ℝ × ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) :
    ∫ p in rect u₁ u₂ v₁ v₂, G (reflV s₂ p) = ∫ p in rect u₁ u₂ (s₂ - v₂) (s₂ - v₁), G p := by
  rw [← (measurePreserving_reflV s₂).setIntegral_preimage_emb (measurableEmbedding_reflV s₂) G,
    preimage_rect_reflV]

/-- Reflection and supplement each reverse the corner increment; together they
preserve it, moving the rectangle to its mirror image. -/
lemma incr_reflSupp (ω : ℝ × ℝ → ℝ) (s₂ u₁ u₂ v₁ v₂ : ℝ) :
    incr (reflSupp ω s₂) u₁ u₂ v₁ v₂ = incr ω u₁ u₂ (s₂ - v₂) (s₂ - v₁) := by
  simp only [incr, reflSupp, reflV]
  ring

/-- **Lemma `lem:sg-changes` (c177b85), reflection half**: `π − ω(u, s₂ − v)` satisfies the
one-sided law on `[0,s₁] × [0,s₂]` whenever `ω` does. -/
lemma oneSidedLaw_reflSupp {ω : ℝ × ℝ → ℝ} {s₁ s₂ w₀ : ℝ} (hlaw : OneSidedLaw ω s₁ s₂ w₀) :
    OneSidedLaw (reflSupp ω s₂) s₁ s₂ w₀ := by
  intro u₁ u₂ v₁ v₂ hP
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
  have hP' : IsSubrect s₁ s₂ u₁ u₂ (s₂ - v₂) (s₂ - v₁) :=
    ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩
  have hint : ∫ p in rect u₁ u₂ v₁ v₂, sin (reflSupp ω s₂ p) =
      ∫ p in rect u₁ u₂ (s₂ - v₂) (s₂ - v₁), sin (ω p) := by
    simp only [reflSupp, sin_pi_sub]
    exact setIntegral_rect_reflV s₂ (fun p => sin (ω p)) u₁ u₂ v₁ v₂
  rw [hint, incr_reflSupp]
  exact hlaw _ _ _ _ hP'

lemma angleIn_reflSupp {ω : ℝ × ℝ → ℝ} {s₁ s₂ ε : ℝ} (hA : AngleIn ω s₁ s₂ ε) :
    AngleIn (reflSupp ω s₂) s₁ s₂ ε := by
  intro p hp
  obtain ⟨h1, h2⟩ := hA _ (reflV_mem_rect hp)
  simp only [reflSupp]
  constructor <;> linarith

lemma continuousOn_reflSupp {ω : ℝ × ℝ → ℝ} {s₁ s₂ : ℝ}
    (hc : ContinuousOn ω (rect 0 s₁ 0 s₂)) : ContinuousOn (reflSupp ω s₂) (rect 0 s₁ 0 s₂) :=
  continuousOn_const.sub
    (hc.comp (continuous_reflV s₂).continuousOn fun _ hp => reflV_mem_rect hp)

/-! ## Step 1: a thin strip of equal width -/

/-- Increments of `n` adjacent strips of width `δ` telescope. -/
lemma sum_incr_strips (g : ℝ × ℝ → ℝ) (δ v₁ v₂ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, incr g (k * δ) ((k + 1) * δ) v₁ v₂ = incr g 0 (n * δ) v₁ v₂ := by
  induction n with
  | zero => simp [incr]
  | succ n ih => rw [Finset.sum_range_succ, ih, incr_add_u, Nat.cast_succ]

/-- **Equal-width strips** (note §6.3): one of the `N` strips
`[k s₁/N, (k+1) s₁/N] × [0,s₂]` has increment at most `2π/N`. No sign is needed. -/
lemma exists_strip {ω : ℝ × ℝ → ℝ} {s₁ s₂ ε : ℝ} {N : ℕ} (hN : 0 < N) (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (hA : AngleIn ω s₁ s₂ ε) (hε : 0 ≤ ε) :
    ∃ k : ℕ, k < N ∧ incr ω (k * (s₁ / N)) ((k + 1) * (s₁ / N)) 0 s₂ ≤ 2 * π / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsum : ∑ k ∈ Finset.range N, incr ω (k * (s₁ / N)) ((k + 1) * (s₁ / N)) 0 s₂ ≤
      ∑ _k ∈ Finset.range N, 2 * π / N := by
    rw [sum_incr_strips, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hN', mul_div_cancel₀ _ hN']
    exact incr_le_two_pi hs₁ hs₂ hA hε
  obtain ⟨k, hk, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hN.ne') hsum
  exact ⟨k, Finset.mem_range.1 hk, hle⟩

/-! ## Step 2: a level set of large measure -/

/-- Every point of `[0,π]` lies in one of the eight intervals `[jπ/8, (j+1)π/8]`. -/
lemma exists_eighth {y : ℝ} (h0 : 0 ≤ y) (hπ : y ≤ π) :
    ∃ j : ℕ, j < 8 ∧ j * (π / 8) ≤ y ∧ y ≤ (j + 1) * (π / 8) := by
  have hp : 0 < π / 8 := by positivity
  set t := y / (π / 8) with ht_def
  have ht : t * (π / 8) = y := div_mul_cancel₀ y hp.ne'
  have ht0 : 0 ≤ t := div_nonneg h0 hp.le
  have ht8 : t ≤ 8 := by
    rw [div_le_iff₀ hp]
    linarith
  refine ⟨min ⌊t⌋₊ 7, by omega, ?_, ?_⟩
  · rw [← ht]
    apply mul_le_mul_of_nonneg_right _ hp.le
    calc ((min ⌊t⌋₊ 7 : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
      _ ≤ t := Nat.floor_le ht0
  · rw [← ht]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rcases le_or_gt ⌊t⌋₊ 7 with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h.le]
      push_cast
      linarith

/-- **Measure pigeonhole**: a function continuous on `[a,b]` with values in
`[0,π]` takes values in an interval of length `π/8` on a compact subset of
`[a,b]` of measure at least `(b − a)/8`. -/
lemma exists_large_level_set {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) (hr : ∀ x ∈ Icc a b, 0 ≤ F x ∧ F x ≤ π) :
    ∃ (c : ℝ) (S : Set ℝ), IsCompact S ∧ S ⊆ Icc a b ∧ (b - a) / 8 ≤ (volume S).toReal ∧
      ∀ x ∈ S, c ≤ F x ∧ F x ≤ c + π / 8 := by
  set A : ℕ → Set ℝ := fun j => Icc a b ∩ F ⁻¹' Icc (j * (π / 8)) ((j + 1) * (π / 8))
    with hA_def
  have cover : Icc a b ⊆ ⋃ j ∈ Finset.range 8, A j := by
    intro x hx
    obtain ⟨j, hj, h1, h2⟩ := exists_eighth (hr x hx).1 (hr x hx).2
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) ⟨hx, h1, h2⟩
  have hvol : ENNReal.ofReal (b - a) ≤ ∑ j ∈ Finset.range 8, volume (A j) := by
    rw [← Real.volume_Icc]
    exact (measure_mono cover).trans (measure_biUnion_finset_le _ _)
  have hex : ∃ j ∈ Finset.range 8, ENNReal.ofReal ((b - a) / 8) ≤ volume (A j) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hlt := ENNReal.sum_lt_sum_of_nonempty (by simp) hcon
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hlt
    have e : (8 : ENNReal) * ENNReal.ofReal ((b - a) / 8) = ENNReal.ofReal (b - a) := by
      rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [e] at hlt
    exact absurd hvol (not_le.2 hlt)
  obtain ⟨j, -, hj⟩ := hex
  have hfin : volume (A j) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
  refine ⟨j * (π / 8), A j, ?_, inter_subset_left, (ENNReal.ofReal_le_iff_le_toReal hfin).1 hj,
    fun x hx => ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  exact isCompact_Icc.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc) inter_subset_left

/-! ## The general lemma -/

set_option linter.unusedVariables false in -- `hη`, see the docstring
/-- **Lemma `lem:product`** (facee23), on `[0,s₁] × [0,s₂]`. If `ω` is continuous with values in
`[0,π]`, every increment is at least `-η`, and `2π/N + 3η ≤ π/4`, then `ω` or its reflected
supplement is at most `θ = 3π/4` on a product of compact sets with `|S₁| ≥ s₁/(8N)` and
`|S₂| ≥ s₂/8`. The paper's `Δ_P g = Δ_{T(P)} ω` in the reflected case is `incr_reflSupp`.
The hypothesis `0 ≤ η` is the paper's; the proof does not use it, since `hincr` on a one-point
rectangle already gives `-η ≤ 0`. -/
theorem productSelection_of_incr_ge {s₁ s₂ η : ℝ} {N : ℕ} {ω : ℝ × ℝ → ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hη : 0 ≤ η) (hN : 0 < N)
    (hNη : 2 * π / N + 3 * η ≤ π / 4)
    (hcont : ContinuousOn ω (rect 0 s₁ 0 s₂))
    (hrange : ∀ p ∈ rect 0 s₁ 0 s₂, 0 ≤ ω p ∧ ω p ≤ π)
    (hincr : ∀ u₁ u₂ v₁ v₂, IsSubrect s₁ s₂ u₁ u₂ v₁ v₂ → -η ≤ incr ω u₁ u₂ v₁ v₂) :
    ∃ (g : ℝ × ℝ → ℝ) (S₁ S₂ : Set ℝ), (g = ω ∨ g = reflSupp ω s₂) ∧
      IsCompact S₁ ∧ IsCompact S₂ ∧ S₁ ⊆ Icc 0 s₁ ∧ S₂ ⊆ Icc 0 s₂ ∧
      s₁ / (8 * N) ≤ volume.real S₁ ∧ s₂ / 8 ≤ volume.real S₂ ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, g (u, v) ≤ theta := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- Step 1: a strip of width `s₁/N` and increment `≤ 2π/N`.
  obtain ⟨k, hk, hkI⟩ := exists_strip hN hs₁.le hs₂.le
    (show AngleIn ω s₁ s₂ 0 from fun p hp => by simpa only [sub_zero] using hrange p hp) le_rfl
  set u₀ := (k : ℝ) * (s₁ / N) with hu₀_def
  set u₁ := ((k : ℝ) + 1) * (s₁ / N) with hu₁_def
  have hu₀ : 0 ≤ u₀ := by positivity
  have hw : u₁ - u₀ = s₁ / N := by rw [hu₀_def, hu₁_def]; ring
  have hu₀₁ : u₀ ≤ u₁ := sub_nonneg.1 (hw ▸ by positivity)
  have hu₁ : u₁ ≤ s₁ := by
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    calc u₁ ≤ N * (s₁ / N) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = s₁ := mul_div_cancel₀ _ hN0.ne'
  -- Step 2: level sets of the two edge traces.
  have m₁ : ∀ u ∈ Icc u₀ u₁, ((u, 0) : ℝ × ℝ) ∈ rect 0 s₁ 0 s₂ := fun u hu =>
    ⟨⟨hu₀.trans hu.1, hu.2.trans hu₁⟩, ⟨le_rfl, hs₂.le⟩⟩
  have m₂ : ∀ v ∈ Icc 0 s₂, ((u₀, v) : ℝ × ℝ) ∈ rect 0 s₁ 0 s₂ := fun v hv =>
    ⟨⟨hu₀, hu₀₁.trans hu₁⟩, hv⟩
  obtain ⟨c₁, S₁, hS₁c, hS₁sub, hS₁vol, hS₁F⟩ := exists_large_level_set
    (F := fun u => ω (u, 0))
    (hcont.comp (continuous_id.prodMk continuous_const).continuousOn m₁)
    fun u hu => hrange _ (m₁ u hu)
  obtain ⟨c₂, S₂, hS₂c, hS₂sub, hS₂vol, hS₂F⟩ := exists_large_level_set
    (F := fun v => ω (u₀, v))
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn m₂)
    fun v hv => hrange _ (m₂ v hv)
  rw [hw, div_div, mul_comm (N : ℝ) 8] at hS₁vol
  rw [sub_zero] at hS₂vol
  have hS₁sub' : S₁ ⊆ Icc 0 s₁ := hS₁sub.trans (Icc_subset_Icc hu₀ hu₁)
  -- Step 3: `ω` lies in `[a, a + π/2]` on `S₁ × S₂`.
  set a := c₁ + c₂ - ω (u₀, 0) - η with ha_def
  have key : ∀ u ∈ S₁, ∀ v ∈ S₂, a ≤ ω (u, v) ∧ ω (u, v) ≤ a + π / 2 := by
    intro u hu v hv
    have hdec := edge_decomposition (ω := ω) u₀ u v
    obtain ⟨hR0, hR1⟩ := remainder_bounds_of_incr_ge hincr hu₀ (hS₁sub hu).1 (hS₁sub hu).2
      hu₁ (hS₂sub hv).1 (hS₂sub hv).2
    obtain ⟨a1, a2⟩ := hS₁F u hu
    obtain ⟨b1, b2⟩ := hS₂F v hv
    constructor <;> linarith
  have hθ : theta = 3 * π / 4 := rfl
  -- Step 4: `g = ω`, or the reflected supplement.
  by_cases ha : a ≤ π / 4
  · refine ⟨ω, S₁, S₂, .inl rfl, hS₁c, hS₂c, hS₁sub', hS₂sub, hS₁vol, hS₂vol, ?_⟩
    intro u hu v hv
    have := (key u hu v hv).2
    rw [hθ]
    linarith
  · replace ha := not_le.1 ha
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) s₂
    refine ⟨reflSupp ω s₂, S₁, (fun v => s₂ - v) ⁻¹' S₂, .inr rfl, hS₁c,
      (Homeomorph.subLeft s₂).isCompact_preimage.2 hS₂c, hS₁sub', ?_, hS₁vol, ?_, ?_⟩
    · intro v hv
      obtain ⟨h1, h2⟩ := hS₂sub hv
      exact ⟨by linarith, by linarith⟩
    · rw [Measure.real, hmp.measure_preimage hS₂c.measurableSet.nullMeasurableSet]
      exact hS₂vol
    · intro u hu v hv
      have := (key u hu _ hv).1
      simp only [reflSupp, reflV]
      rw [hθ]
      linarith

/-! ## The case of the one-sided law -/

/-- **The selected product for `thm:one-sided`** (`ProductSelectionStmt`): the general lemma with
`η = 0`, `N = 8`. The increments are nonnegative by the one-sided law (`incr_nonneg`). -/
theorem productSelection : ProductSelectionStmt := by
  intro s₁ s₂ w₀ ε ω hs₁ hs₂ hw hε _ hcont hA hlaw
  obtain ⟨g, S₁, S₂, hg, hS₁, hS₂, hS₁', hS₂', hm₁, hm₂, hθ⟩ :=
    productSelection_of_incr_ge (η := 0) (N := 8) hs₁ hs₂ le_rfl (by norm_num)
      (by push_cast; linarith) hcont
      (fun p hp => ⟨by linarith [(hA p hp).1], by linarith [(hA p hp).2]⟩)
      fun _ _ _ _ hP => by rw [neg_zero]; exact incr_nonneg hlaw hw.le hA hε.le hP
  have hm₁' : s₁ / 64 ≤ volume.real S₁ := by
    convert hm₁ using 2
    norm_num
  rcases hg with rfl | rfl
  · exact ⟨_, S₁, S₂, hcont, hA, hlaw, hS₁, hS₂, hS₁', hS₂', hm₁', hm₂, hθ⟩
  · exact ⟨_, S₁, S₂, continuousOn_reflSupp hcont, angleIn_reflSupp hA, oneSidedLaw_reflSupp hlaw,
      hS₁, hS₂, hS₁', hS₂', hm₁', hm₂, hθ⟩

end QHTSmooth
