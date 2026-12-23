import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # C¹ approximation for compactly supported functions

An analytic ingredient for local pullback Stokes, separate from the rectangle
identity. The same normalized convolution approximates values and derivatives.
-/

noncomputable section

open Set Filter Function Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace QHTSmooth

/-- A compactly supported global C¹ scalar function on the plane admits smooth
approximations with a common uniform error for its values and first derivative. -/
theorem exists_smooth_approx_value_fderiv
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 2 F ∧
      (∀ x, dist (F x) (f x) ≤ ε) ∧
      ∀ x, dist (fderiv ℝ F x) (fderiv ℝ f x) ≤ ε := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.uniformContinuous_iff.mp
    (hfc.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuous_iff.mp
    ((hfc.fderiv ℝ).uniformContinuous_of_continuous hdf) ε hε
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let F := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hL : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (ℝ × ℝ) =
      (lsmul ℝ ℝ : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro L
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hFder (x : ℝ × ℝ) :
      fderiv ℝ F x =
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
    have hd := hfc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
      (φ.continuous_normed (μ := volume)).locallyIntegrable hf x
    simpa only [hL] using hd.fderiv
  refine ⟨F, (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
    (φ.contDiff_normed (μ := volume)) hf.continuous.locallyIntegrable, ?_, ?_⟩
  · intro x
    apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    exact (h₀ ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  · intro x
    rw [hFder]
    apply φ.dist_normed_convolution_le hdf.aestronglyMeasurable
    intro y hy
    exact (h₁ ((mem_ball.mp hy).trans_le (min_le_right _ _))).le

end QHTSmooth
