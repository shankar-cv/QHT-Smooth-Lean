import QHTSmooth.SquareEstimate.StokesC1
import QHTSmooth.SquareEstimate.StokesLocal

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace QHTSmooth

/-- Scalar pullback Stokes on an arbitrary closed coordinate rectangle. Both
functions need only be C¹ on its given open neighborhood. The four boundary
integrals run counterclockwise: bottom, right, reversed top, reversed left. -/
theorem rectangle_stokes_of_contDiffOn_one
    (f g : ℝ × ℝ → ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hP : Icc a b ×ˢ Icc c d ⊆ U) :
    (∫ u in a..b, g (u,c) * fderiv ℝ f (u,c) (1,0)) +
      (∫ v in c..d, g (b,v) * fderiv ℝ f (b,v) (0,1)) -
      (∫ u in a..b, g (u,d) * fderiv ℝ f (u,d) (1,0)) -
      (∫ v in c..d, g (a,v) * fderiv ℝ f (a,v) (0,1)) =
    ∫ u in a..b, ∫ v in c..d,
      fderiv ℝ g (u,v) (1,0) * fderiv ℝ f (u,v) (0,1) -
      fderiv ℝ g (u,v) (0,1) * fderiv ℝ f (u,v) (1,0) := by
  have hcompact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨F, hF, hFc, hFeq⟩ := exists_contDiff_compact_extension hcompact hU hP hf
  obtain ⟨G, hG, _, hGeq⟩ := exists_contDiff_compact_extension hcompact hU hP hg
  have h := rectangle_stokes_of_contDiff_one_compact F G hF hFc hG a b c d hab hcd
  have hline (p : ℝ → ℝ × ℝ) (e : ℝ × ℝ) (s t : ℝ)
      (hp : ∀ x ∈ uIcc s t, p x ∈ Icc a b ×ˢ Icc c d) :
      (∫ x in s..t, G (p x) * fderiv ℝ F (p x) e) =
        ∫ x in s..t, g (p x) * fderiv ℝ f (p x) e := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [(hGeq (p x) (hp x hx)).eq_of_nhds,
      (hFeq (p x) (hp x hx)).fderiv_eq]
  have hbottom := hline (fun u => (u,c)) (1,0) a b (by
    intro u hu
    exact ⟨by simpa [uIcc_of_le hab.le] using hu, ⟨le_rfl, hcd.le⟩⟩)
  have hright := hline (fun v => (b,v)) (0,1) c d (by
    intro v hv
    exact ⟨⟨hab.le, le_rfl⟩, by simpa [uIcc_of_le hcd.le] using hv⟩)
  have htop := hline (fun u => (u,d)) (1,0) a b (by
    intro u hu
    exact ⟨by simpa [uIcc_of_le hab.le] using hu, ⟨hcd.le, le_rfl⟩⟩)
  have hleft := hline (fun v => (a,v)) (0,1) c d (by
    intro v hv
    exact ⟨⟨le_rfl, hab.le⟩, by simpa [uIcc_of_le hcd.le] using hv⟩)
  have harea : (∫ u in a..b, ∫ v in c..d,
      fderiv ℝ G (u,v) (1,0) * fderiv ℝ F (u,v) (0,1) -
      fderiv ℝ G (u,v) (0,1) * fderiv ℝ F (u,v) (1,0)) =
      ∫ u in a..b, ∫ v in c..d,
      fderiv ℝ g (u,v) (1,0) * fderiv ℝ f (u,v) (0,1) -
      fderiv ℝ g (u,v) (0,1) * fderiv ℝ f (u,v) (1,0) := by
    apply intervalIntegral.integral_congr
    intro u hu
    apply intervalIntegral.integral_congr
    intro v hv
    have hp : (u,v) ∈ Icc a b ×ˢ Icc c d :=
      ⟨by simpa [uIcc_of_le hab.le] using hu, by simpa [uIcc_of_le hcd.le] using hv⟩
    dsimp only
    rw [(hFeq (u,v) hp).fderiv_eq, (hGeq (u,v) hp).fderiv_eq]
  rw [hbottom, hright, htop, hleft, harea] at h
  exact h

end QHTSmooth
