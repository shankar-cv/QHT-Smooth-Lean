import QHTSmooth.SquareEstimate.StokesApprox
import QHTSmooth.SquareEstimate.StokesSmooth
import QHTSmooth.SquareEstimate.StokesLimit
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QHTSmooth

/-- The C¹ rectangle identity for a compactly supported potential. The local
version below removes the global and support hypotheses by a proved extension. -/
theorem rectangle_stokes_of_contDiff_one_compact
    (f g : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (∫ u in a..b, g (u,c) * fderiv ℝ f (u,c) (1,0)) +
      (∫ v in c..d, g (b,v) * fderiv ℝ f (b,v) (0,1)) -
      (∫ u in a..b, g (u,d) * fderiv ℝ f (u,d) (1,0)) -
      (∫ v in c..d, g (a,v) * fderiv ℝ f (a,v) (0,1)) =
    ∫ u in a..b, ∫ v in c..d,
      fderiv ℝ g (u,v) (1,0) * fderiv ℝ f (u,v) (0,1) -
      fderiv ℝ g (u,v) (0,1) * fderiv ℝ f (u,v) (1,0) := by
  classical
  have heps (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose F hF _ hFD using fun n => exists_smooth_approx_value_fderiv hf hfc (heps n)
  let P := Icc a b ×ˢ Icc c d
  have hPc : IsCompact P := isCompact_Icc.prod isCompact_Icc
  have hD : TendstoUniformlyOn (fun n p => fderiv ℝ (F n) p)
      (fderiv ℝ f) atTop P := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hh : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      (tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε
    filter_upwards [hh] with n hn p hp
    rw [dist_comm]
    exact (hFD n p).trans_lt hn
  have hDe (e : ℝ × ℝ) :
      TendstoUniformlyOn (fun n p => fderiv ℝ (F n) p e)
        (fun p => fderiv ℝ f p e) atTop P := by
    exact (ContinuousLinearMap.apply ℝ ℝ e).uniformContinuous.comp_tendstoUniformlyOn hD
  have hDeC (n : ℕ) (e : ℝ × ℝ) : Continuous (fun p => fderiv ℝ (F n) p e) :=
    ((hF n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfeC (e : ℝ × ℝ) : Continuous (fun p => fderiv ℝ f p e) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgeC (e : ℝ × ℝ) : Continuous (fun p => fderiv ℝ g p e) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hboundary (e : ℝ × ℝ) :
      TendstoUniformlyOn (fun n p => g p * fderiv ℝ (F n) p e)
        (fun p => g p * fderiv ℝ f p e) atTop P :=
    tendstoUniformlyOn_mul_fixed_of_compact hPc hg.continuous.continuousOn (hDe e)
  have hedge (e : ℝ × ℝ) (k : ℝ → ℝ × ℝ) (hk : Continuous k)
      (l r : ℝ) (hmap : MapsTo k (uIcc l r) P) :
      Tendsto (fun n => ∫ t in l..r, g (k t) * fderiv ℝ (F n) (k t) e) atTop
        (𝓝 (∫ t in l..r, g (k t) * fderiv ℝ f (k t) e)) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall fun n => ((hg.continuous.mul (hDeC n e)).comp hk).continuousOn)
    exact ((hboundary e).comp k).mono hmap
  have hbot := hedge (1,0) (fun u => (u,c)) (continuous_id.prodMk continuous_const) a b
    (fun u hu => ⟨by simpa [uIcc_of_le hab.le] using hu, left_mem_Icc.mpr hcd.le⟩)
  have hright := hedge (0,1) (fun v => (b,v)) (continuous_const.prodMk continuous_id) c d
    (fun v hv => ⟨right_mem_Icc.mpr hab.le, by simpa [uIcc_of_le hcd.le] using hv⟩)
  have htop := hedge (1,0) (fun u => (u,d)) (continuous_id.prodMk continuous_const) a b
    (fun u hu => ⟨by simpa [uIcc_of_le hab.le] using hu, right_mem_Icc.mpr hcd.le⟩)
  have hleft := hedge (0,1) (fun v => (a,v)) (continuous_const.prodMk continuous_id) c d
    (fun v hv => ⟨left_mem_Icc.mpr hab.le, by simpa [uIcc_of_le hcd.le] using hv⟩)
  have hJ := (tendstoUniformlyOn_mul_fixed_of_compact hPc (hgeC (1,0)).continuousOn
      (hDe (0,1))).sub
    (tendstoUniformlyOn_mul_fixed_of_compact hPc (hgeC (0,1)).continuousOn (hDe (1,0)))
  have harea := tendsto_iterated_integral_of_uniformly hab.le hcd.le
    (fun n => (((hgeC (1,0)).mul (hDeC n (0,1))).sub
      ((hgeC (0,1)).mul (hDeC n (1,0)))).continuousOn)
    ((((hgeC (1,0)).mul (hfeC (0,1))).sub
      ((hgeC (0,1)).mul (hfeC (1,0)))).continuousOn) hJ
  apply tendsto_nhds_unique (((hbot.add hright).sub htop).sub hleft)
  apply harea.congr'
  exact Eventually.of_forall fun n =>
    (rectangle_stokes_of_contDiffOn_two (F n) g isOpen_univ
      (hF n).contDiffOn hg.contDiffOn a b c d hab hcd (subset_univ _)).symm

end QHTSmooth
