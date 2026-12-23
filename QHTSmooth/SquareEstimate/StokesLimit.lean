import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter
open scoped Topology

namespace QHTSmooth

/-! Limit stability helpers for the bounded C¹ Stokes interface. These lemmas do not
construct smooth approximants or prove Stokes' identity. -/

/-- Uniform convergence of continuous integrands on a compact interval passes
through its oriented interval integral. -/
theorem tendsto_interval_integral_of_uniformly
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hlim : TendstoUniformlyOn F f atTop (Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
  · exact Eventually.of_forall fun n => by simpa only [uIcc_of_le hab] using hF n
  · simpa only [uIcc_of_le hab] using hlim

/-- Multiplication by a fixed continuous scalar preserves uniform convergence
on a compact set. -/
theorem tendstoUniformlyOn_mul_fixed_of_compact
    {α ι : Type*} [TopologicalSpace α] {l : Filter ι} {s : Set α}
    {F : ι → α → ℝ} {f g : α → ℝ} (hs : IsCompact s)
    (hg : ContinuousOn g s) (hlim : TendstoUniformlyOn F f l s) :
    TendstoUniformlyOn (fun n x => g x * F n x) (fun x => g x * f x) l s := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hg
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < |M| + 1 := by linarith [abs_nonneg M]
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) (ε / (|M| + 1))
    (div_pos hε hden)] with n hn x hx
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  calc
    ‖g x‖ * ‖f x - F n x‖ ≤ (|M| + 1) * ‖f x - F n x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (hM x hx).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    _ < (|M| + 1) * (ε / (|M| + 1)) := by
      exact mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hn x hx) hden
    _ = ε := mul_div_cancel₀ ε hden.ne'

/-- Uniform convergence of continuous integrands on a closed rectangle passes
through its area integral. Only values on the indicated rectangle are constrained. -/
theorem tendsto_rectangle_integral_of_uniformly
    {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc a b ×ˢ Icc c d))
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hlim : TendstoUniformlyOn F f atTop (Icc a b ×ˢ Icc c d)) :
    Tendsto (fun n => ∫ p in Icc a b ×ˢ Icc c d, F n p) atTop
      (𝓝 (∫ p in Icc a b ×ˢ Icc c d, f p)) := by
  have hcompact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hfi : IntegrableOn f (Icc a b ×ˢ Icc c d) := hf.integrableOn_compact hcompact
  have hFi (n : ℕ) : IntegrableOn (F n) (Icc a b ×ˢ Icc c d) :=
    (hF n).integrableOn_compact hcompact
  have hbound : ∀ᶠ n in atTop, ∀ p ∈ Icc a b ×ˢ Icc c d, ‖F n p‖ ≤ ‖f p‖ + 1 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one] with n hn p hp
    have hdist : ‖F n p - f p‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hn p hp
    calc
      ‖F n p‖ ≤ ‖F n p - f p‖ + ‖f p‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖f p‖ + 1 := by linarith
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖ + 1)
  · exact Eventually.of_forall fun n => (hFi n).aestronglyMeasurable
  · filter_upwards [hbound] with n hn
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp => hn p hp
  · exact hfi.norm.add (integrableOn_const hcompact.measure_ne_top)
  · exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono
      fun p hp => hlim.tendsto_at hp

/-- The same stability statement in the nested interval-integral convention
used by the scalar rectangle Stokes formula. -/
theorem tendsto_iterated_integral_of_uniformly
    {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ∀ n, ContinuousOn (F n) (Icc a b ×ˢ Icc c d))
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hlim : TendstoUniformlyOn F f atTop (Icc a b ×ˢ Icc c d)) :
    Tendsto (fun n => ∫ x in a..b, ∫ y in c..d, F n (x,y)) atTop
      (𝓝 (∫ x in a..b, ∫ y in c..d, f (x,y))) := by
  have heq (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
      (∫ p in Icc a b ×ˢ Icc c d, g p) = ∫ x in a..b, ∫ y in c..d, g (x,y) := by
    have hi : IntegrableOn g (Icc a b ×ˢ Icc c d) := hg.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc c d))
    rw [Measure.volume_eq_prod] at hi
    rw [Measure.volume_eq_prod, setIntegral_prod g hi]
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
      integral_Icc_eq_integral_Ioc]
  simpa only [← heq f hf, ← heq _ (hF _)] using
    tendsto_rectangle_integral_of_uniformly hF hf hlim

end QHTSmooth
