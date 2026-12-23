/-
# Cumulative coordinates and the quantile pushforward (P-4(a), part of `CompressionStmt`)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex`, §2, "The mixed derivative in
cumulative coordinates" (before `(eq:compressed-sine)` (c177b85)). For `S ⊆ [0,s]`,

* `P(x) = |S ∩ [0,x]|` (`cumul`), nondecreasing and `1`-Lipschitz;
* `q(t) = inf {x ∈ [0,s] : P(x) ≥ t}` (`quantile`), for `0 < t < |S|`.

The paper's argument, made explicit:

1. **Galois connection** (`quantile_le_iff`). For `0 < t ≤ |S|` and every `x`,
   `q(t) ≤ x ↔ t ≤ P(x)`. The infimum is attained because `P` is continuous.
2. **Pushforward** (`map_quantile`). Both `q_*(vol|_(0,|S|))` and `vol|_S`
   give the half-line `(−∞, x]` the mass `P(x)`, so they are equal
   (`Measure.ext_of_Iic`). `q` is monotone on `(0,|S|)`, hence a.e.-measurable.
3. `P(q(t)) = t` for `0 < t < |S|` (`cumul_quantile`), by continuity.

No measurability or compactness of `S` is needed, only `S ⊆ [0,s]`.

The pushforward serves the compression route, kept in Lean as an alternate proof. `cumul`,
`quantile` and `cumul_quantile` also give the endpoint cuts in `Iteration.lean`.
-/
import Mathlib

open Real MeasureTheory Set Filter Topology

namespace QHTSmooth

/-- The cumulative function `P(x) = |S ∩ [0,x]|`. -/
noncomputable def cumul (S : Set ℝ) (x : ℝ) : ℝ := volume.real (S ∩ Icc 0 x)

/-- The generalized inverse `q(t) = inf {x ∈ [0,s] : P(x) ≥ t}`. -/
noncomputable def quantile (S : Set ℝ) (s t : ℝ) : ℝ :=
  sInf {x | x ∈ Icc 0 s ∧ t ≤ cumul S x}

/-! ## The cumulative function -/

lemma volume_inter_Icc_ne_top (S : Set ℝ) (a b : ℝ) : volume (S ∩ Icc a b) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne

lemma cumul_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ cumul S x := measureReal_nonneg

lemma cumul_mono (S : Set ℝ) : Monotone (cumul S) := fun _ y hxy =>
  measureReal_mono (inter_subset_inter_right _ (Icc_subset_Icc_right hxy))
    (volume_inter_Icc_ne_top S 0 y)

lemma cumul_le_add {S : Set ℝ} {x y : ℝ} (hxy : x ≤ y) : cumul S y ≤ cumul S x + (y - x) := by
  have hsub : S ∩ Icc 0 y ⊆ (S ∩ Icc 0 x) ∪ Ioc x y := by
    rintro z ⟨hzS, hz0, hzy⟩
    by_cases hzx : z ≤ x
    · exact Or.inl ⟨hzS, hz0, hzx⟩
    · exact Or.inr ⟨not_le.mp hzx, hzy⟩
  have hfin : volume ((S ∩ Icc 0 x) ∪ Ioc x y) ≠ ⊤ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(volume_inter_Icc_ne_top S 0 x).lt_top, measure_Ioc_lt_top⟩) |>.ne
  calc cumul S y ≤ volume.real ((S ∩ Icc 0 x) ∪ Ioc x y) := measureReal_mono hsub hfin
    _ ≤ volume.real (S ∩ Icc 0 x) + volume.real (Ioc x y) := measureReal_union_le _ _
    _ = cumul S x + (y - x) := by rw [Real.volume_real_Ioc_of_le hxy]; rfl

lemma lipschitzWith_cumul (S : Set ℝ) : LipschitzWith 1 (cumul S) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cumul_mono S h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [cumul_le_add (S := S) h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (cumul_mono S h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [cumul_le_add (S := S) h]

lemma continuous_cumul (S : Set ℝ) : Continuous (cumul S) := (lipschitzWith_cumul S).continuous

lemma cumul_of_neg {S : Set ℝ} {x : ℝ} (hx : x < 0) : cumul S x = 0 := by
  rw [cumul, Icc_eq_empty (not_le.mpr hx), inter_empty, measureReal_empty]

lemma cumul_zero (S : Set ℝ) : cumul S 0 = 0 := by
  rw [cumul, Icc_self, measureReal_def,
    measure_mono_null inter_subset_right Real.volume_singleton, ENNReal.toReal_zero]

/-- `P(x) = |S|` once `x ≥ s`. -/
lemma cumul_of_le {S : Set ℝ} {s x : ℝ} (hS : S ⊆ Icc 0 s) (hx : s ≤ x) :
    cumul S x = volume.real S := by
  rw [cumul, inter_eq_left.mpr (hS.trans (Icc_subset_Icc_right hx))]

/-! ## The Galois connection -/

section Galois

variable {S : Set ℝ} {s t : ℝ}

lemma quantile_set_bddBelow : BddBelow {x | x ∈ Icc 0 s ∧ t ≤ cumul S x} :=
  ⟨0, fun _ hx => hx.1.1⟩

lemma quantile_set_nonempty (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (ht : t ≤ volume.real S) :
    {x | x ∈ Icc 0 s ∧ t ≤ cumul S x}.Nonempty :=
  ⟨s, ⟨hs, le_rfl⟩, by rw [cumul_of_le hS le_rfl]; exact ht⟩

lemma quantile_set_isClosed : IsClosed {x | x ∈ Icc 0 s ∧ t ≤ cumul S x} :=
  isClosed_Icc.inter (isClosed_le continuous_const (continuous_cumul S))

/-- The infimum is attained: `q(t) ∈ [0,s]` and `t ≤ P(q(t))`. -/
lemma quantile_mem (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (ht : t ≤ volume.real S) :
    quantile S s t ∈ Icc 0 s ∧ t ≤ cumul S (quantile S s t) :=
  quantile_set_isClosed.csInf_mem (quantile_set_nonempty hS hs ht) quantile_set_bddBelow

/-- **Galois connection.** `q(t) ≤ x ↔ t ≤ P(x)`, for `0 < t ≤ |S|` and every `x`. -/
lemma quantile_le_iff (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (ht0 : 0 < t) (ht : t ≤ volume.real S)
    (x : ℝ) : quantile S s t ≤ x ↔ t ≤ cumul S x := by
  obtain ⟨⟨hq0, hqs⟩, hPq⟩ := quantile_mem hS hs ht
  constructor
  · intro hqx
    exact hPq.trans (cumul_mono S hqx)
  · intro htx
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [cumul_of_neg hx0] at htx; linarith
    rcases le_or_gt x s with hxs | hxs
    · exact csInf_le quantile_set_bddBelow ⟨⟨hx0, hxs⟩, htx⟩
    · exact hqs.trans hxs.le

lemma monotoneOn_quantile (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) :
    MonotoneOn (quantile S s) (Ioo 0 (volume.real S)) := by
  intro t ht t' ht' htt'
  exact csInf_le_csInf quantile_set_bddBelow (quantile_set_nonempty hS hs ht'.2.le)
    fun x hx => ⟨hx.1, htt'.trans hx.2⟩

/-- `P(q(t)) = t` for `0 < t < |S|`. -/
lemma cumul_quantile (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (ht0 : 0 < t) (ht : t ≤ volume.real S) :
    cumul S (quantile S s t) = t := by
  obtain ⟨⟨hq0, hqs⟩, hPq⟩ := quantile_mem hS hs ht
  refine le_antisymm (not_lt.mp fun hlt => ?_) hPq
  -- `q(t) > 0`, since `P(0) = 0 < t`
  have hqpos : 0 < quantile S s t := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    · rw [← h, cumul_zero] at hPq; linarith
  -- `P > t` on a left neighbourhood of `q(t)`, which contradicts minimality
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
    ((continuous_cumul S).continuousAt.eventually (lt_mem_nhds hlt)) ⟨0, hqpos⟩
  set y := max ((l + quantile S s t) / 2) (quantile S s t / 2)
  have hy1 : l < y := lt_max_of_lt_left (by linarith)
  have hy2 : y < quantile S s t := max_lt (by linarith) (by linarith)
  have hy0 : 0 ≤ y := le_max_of_le_right (by linarith)
  have hPy : t < cumul S y := hsub ⟨hy1, hy2.le⟩
  have := (quantile_le_iff hS hs ht0 ht y).mpr hPy.le
  linarith

end Galois

/-! ## The pushforward -/

/-- **Quantile pushforward.** `q` sends Lebesgue measure on `(0,|S|)` to Lebesgue
measure restricted to `S`. -/
theorem map_quantile {S : Set ℝ} {s : ℝ} (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) :
    Measure.map (quantile S s) (volume.restrict (Ioo 0 (volume.real S))) =
      volume.restrict S := by
  set m := volume.real S
  have hSfin : volume S ≠ ⊤ := ((measure_mono hS).trans_lt measure_Icc_lt_top).ne
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSfin
  have hae : AEMeasurable (quantile S s) (volume.restrict (Ioo 0 m)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_quantile hS hs)
  refine (Measure.ext_of_Iic _ _ fun x => ?_).symm
  rw [Measure.restrict_apply measurableSet_Iic, Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  -- left side: `|S ∩ (−∞,x]| = P(x)`
  have hL : Iic x ∩ S = S ∩ Icc 0 x := by
    ext z; constructor
    · rintro ⟨hzx, hzS⟩; exact ⟨hzS, (hS hzS).1, hzx⟩
    · rintro ⟨hzS, _, hzx⟩; exact ⟨hzx, hzS⟩
  -- right side: `{t ∈ (0,m) : q t ≤ x} = (0,m) ∩ (−∞, P x]`
  have hR : quantile S s ⁻¹' Iic x ∩ Ioo 0 m = Ioo 0 m ∩ Iic (cumul S x) := by
    ext t; constructor
    · rintro ⟨htx, ht⟩; exact ⟨ht, (quantile_le_iff hS hs ht.1 ht.2.le x).mp htx⟩
    · rintro ⟨ht, htx⟩; exact ⟨(quantile_le_iff hS hs ht.1 ht.2.le x).mpr htx, ht⟩
  rw [hL, hR, ← ofReal_measureReal (volume_inter_Icc_ne_top S 0 x)]
  change ENNReal.ofReal (cumul S x) = _
  have hPm : cumul S x ≤ m :=
    measureReal_mono inter_subset_left hSfin
  rcases hPm.lt_or_eq with hlt | heq
  · have : Ioo 0 m ∩ Iic (cumul S x) = Ioc 0 (cumul S x) := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [this, Real.volume_Ioc, sub_zero]
  · rw [heq, inter_eq_left.mpr fun _ (ht : _ ∈ Ioo 0 m) => mem_Iic.mpr ht.2.le, Real.volume_Ioo, sub_zero]

end QHTSmooth
