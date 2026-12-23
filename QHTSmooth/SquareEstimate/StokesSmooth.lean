import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set MeasureTheory
open scoped Topology

namespace QHTSmooth

/-- Smooth helper for pullback Stokes: the potential `f` is locally C² and the
coefficient `g` locally C¹. This is not the C¹/C¹ rectangle theorem. -/
theorem rectangle_stokes_of_contDiffOn_two
    (f g : ℝ × ℝ → ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 1 g U)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hP : Icc a b ×ˢ Icc c d ⊆ U) :
    (∫ u in a..b, g (u,c) * fderiv ℝ f (u,c) (1,0)) +
      (∫ v in c..d, g (b,v) * fderiv ℝ f (b,v) (0,1)) -
      (∫ u in a..b, g (u,d) * fderiv ℝ f (u,d) (1,0)) -
      (∫ v in c..d, g (a,v) * fderiv ℝ f (a,v) (0,1)) =
    ∫ u in a..b, ∫ v in c..d,
      fderiv ℝ g (u,v) (1,0) * fderiv ℝ f (u,v) (0,1) -
      fderiv ℝ g (u,v) (0,1) * fderiv ℝ f (u,v) (1,0) := by
  let A : ℝ × ℝ → ℝ := fun p => g p * fderiv ℝ f p (0,1)
  let B : ℝ × ℝ → ℝ := fun p => -(g p * fderiv ℝ f p (1,0))
  have hq : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  have hA : ContDiffOn ℝ 1 A U := hg.mul (hq.clm_apply contDiffOn_const)
  have hB : ContDiffOn ℝ 1 B U := (hg.mul (hq.clm_apply contDiffOn_const)).neg
  have hAU := hA.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hBU := hB.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hi : IntegrableOn
      (fun p => fderiv ℝ A p (1,0) + fderiv ℝ B p (0,1))
      (Icc a b ×ˢ Icc c d) :=
    (((hAU.clm_apply continuousOn_const).add
      (hBU.clm_apply continuousOn_const)).mono hP).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  have hder (p : ℝ × ℝ) (hp : p ∈ U) :
      fderiv ℝ A p (1,0) + fderiv ℝ B p (0,1) =
        fderiv ℝ g p (1,0) * fderiv ℝ f p (0,1) -
        fderiv ℝ g p (0,1) * fderiv ℝ f p (1,0) := by
    have hfp := (hf p hp).contDiffAt (hU.mem_nhds hp)
    have hgp := ((hg p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    have hqp := ((hq p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    have he₁ := hqp.clm_apply (differentiableAt_const (1,0))
    have he₂ := hqp.clm_apply (differentiableAt_const (0,1))
    have hsym := hfp.isSymmSndFDerivAt (by norm_num)
    dsimp [A, B]
    rw [fderiv_fun_mul hgp he₂, fderiv_fun_neg, fderiv_fun_mul hgp he₁,
      fderiv_clm_apply hqp (differentiableAt_const (0,1)),
      fderiv_clm_apply hqp (differentiableAt_const (1,0))]
    simp only [add_apply, smul_apply,
      neg_apply, fderiv_const_apply, zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_zero,
      smul_eq_mul, zero_add]
    rw [hsym (1,0) (0,1)]
    ring
  have hrect (p : ℝ × ℝ)
      (hp : p ∈ Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d)) :
      p ∈ U := by
    apply hP
    simpa [min_eq_left hab.le, max_eq_right hab.le,
      min_eq_left hcd.le, max_eq_right hcd.le] using
      show p ∈ Icc (min a b) (max a b) ×ˢ Icc (min c d) (max c d) from
        ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have h := integral2_divergence_prod_of_hasFDerivAt A B
    (fderiv ℝ A) (fderiv ℝ B) a c b d
    (hA.continuousOn.mono (by simpa [uIcc_of_le hab.le, uIcc_of_le hcd.le] using hP))
    (hB.continuousOn.mono (by simpa [uIcc_of_le hab.le, uIcc_of_le hcd.le] using hP))
    (fun p hp => (((hA p (hrect p hp)).contDiffAt
      (hU.mem_nhds (hrect p hp))).differentiableAt (by norm_num)).hasFDerivAt)
    (fun p hp => (((hB p (hrect p hp)).contDiffAt
      (hU.mem_nhds (hrect p hp))).differentiableAt (by norm_num)).hasFDerivAt)
    (by simpa [uIcc_of_le hab.le, uIcc_of_le hcd.le] using hi)
  have heq : (∫ u in a..b, ∫ v in c..d,
      fderiv ℝ A (u,v) (1,0) + fderiv ℝ B (u,v) (0,1)) =
      ∫ u in a..b, ∫ v in c..d,
      fderiv ℝ g (u,v) (1,0) * fderiv ℝ f (u,v) (0,1) -
      fderiv ℝ g (u,v) (0,1) * fderiv ℝ f (u,v) (1,0) := by
    apply intervalIntegral.integral_congr
    intro u hu
    apply intervalIntegral.integral_congr
    intro v hv
    apply hder _ (hP ⟨?_, ?_⟩)
    · simpa [uIcc_of_le hab.le] using hu
    · simpa [uIcc_of_le hcd.le] using hv
  rw [heq] at h
  simp only [A, B, intervalIntegral.integral_neg] at h
  linarith

end QHTSmooth
