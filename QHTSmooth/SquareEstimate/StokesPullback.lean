import QHTSmooth.SquareEstimate.StokesC1Local

open Set MeasureTheory
open scoped Topology ContDiff

namespace QHTSmooth

private theorem iterated_finsetSum {m : ℕ} {H : Fin m → ℝ × ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ∀ i, ContinuousOn (H i) (Icc a b ×ˢ Icc c d)) :
    (∫ u in a..b, ∫ v in c..d, ∑ i : Fin m, H i (u,v)) =
      ∑ i : Fin m, ∫ u in a..b, ∫ v in c..d, H i (u,v) := by
  have heq (g : ℝ × ℝ → ℝ) (hg : IntegrableOn g (Icc a b ×ˢ Icc c d)) :
      (∫ p in Icc a b ×ˢ Icc c d, g p) = ∫ u in a..b, ∫ v in c..d, g (u,v) := by
    rw [Measure.volume_eq_prod] at hg
    rw [Measure.volume_eq_prod, setIntegral_prod g hg]
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
      integral_Icc_eq_integral_Ioc]
  have hi (i : Fin m) : IntegrableOn (H i) (Icc a b ×ˢ Icc c d) :=
    (hH i).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← heq _ (integrable_finsetSum _ (fun i _ => hi i))]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [heq _ (hi _)]

/-- Pullback Stokes for a smooth scalar one-form on a finite-dimensional real
space along a C¹ map from an open neighborhood of the closed rectangle.
The four boundary terms have counterclockwise orientation. -/
theorem rectangle_pullback_stokes
    {m : ℕ} (F : ℝ × ℝ → (Fin m → ℝ))
    (α : Fin m → (Fin m → ℝ) → ℝ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hα : ∀ i, ContDiff ℝ ∞ (α i))
    (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hP : Icc a b ×ˢ Icc c d ⊆ U) :
    (∫ u in a..b, ∑ i : Fin m, α i (F (u,c)) * (fderiv ℝ F (u,c) (1,0)) i) +
      (∫ v in c..d, ∑ i : Fin m, α i (F (b,v)) * (fderiv ℝ F (b,v) (0,1)) i) -
      (∫ u in a..b, ∑ i : Fin m, α i (F (u,d)) * (fderiv ℝ F (u,d) (1,0)) i) -
      (∫ v in c..d, ∑ i : Fin m, α i (F (a,v)) * (fderiv ℝ F (a,v) (0,1)) i) =
    ∫ u in a..b, ∫ v in c..d, ∑ i : Fin m, (
      fderiv ℝ (α i) (F (u,v)) (fderiv ℝ F (u,v) (1,0)) *
        (fderiv ℝ F (u,v) (0,1)) i -
      fderiv ℝ (α i) (F (u,v)) (fderiv ℝ F (u,v) (0,1)) *
        (fderiv ℝ F (u,v) (1,0)) i) := by
  let f : Fin m → ℝ × ℝ → ℝ := fun i p => F p i
  let g : Fin m → ℝ × ℝ → ℝ := fun i p => α i (F p)
  have hf (i : Fin m) : ContDiffOn ℝ 1 (f i) U := contDiffOn_pi.mp hF i
  have hg (i : Fin m) : ContDiffOn ℝ 1 (g i) U :=
    ((hα i).of_le (by simp)).comp_contDiffOn hF
  let A : Fin m → ℝ × ℝ → (ℝ × ℝ) → ℝ :=
    fun i p e => g i p * fderiv ℝ (f i) p e
  let J : Fin m → ℝ × ℝ → ℝ := fun i p =>
    fderiv ℝ (g i) p (1,0) * fderiv ℝ (f i) p (0,1) -
    fderiv ℝ (g i) p (0,1) * fderiv ℝ (f i) p (1,0)
  have hdf (i : Fin m) := (hf i).continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hdg (i : Fin m) := (hg i).continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hA (i : Fin m) (e : ℝ × ℝ) : ContinuousOn (fun p => A i p e) U :=
    (hg i).continuousOn.mul ((hdf i).clm_apply continuousOn_const)
  have hJ (i : Fin m) : ContinuousOn (J i) U :=
    (((hdg i).clm_apply continuousOn_const).mul
      ((hdf i).clm_apply continuousOn_const)).sub
      (((hdg i).clm_apply continuousOn_const).mul
        ((hdf i).clm_apply continuousOn_const))
  have hline (p : ℝ → ℝ × ℝ) (e : ℝ × ℝ) (s t : ℝ)
      (hp : ContinuousOn p (uIcc s t))
      (hmem : MapsTo p (uIcc s t) U) :
      (∫ x in s..t, ∑ i : Fin m, A i (p x) e) = ∑ i : Fin m, ∫ x in s..t, A i (p x) e := by
    apply intervalIntegral.integral_finsetSum
    intro i _
    exact ((hA i e).comp hp hmem).intervalIntegrable
  have hbottom := hline (fun u => (u,c)) (1,0) a b (by fun_prop) (by
    intro u hu; exact hP ⟨by simpa [uIcc_of_le hab.le] using hu, ⟨le_rfl, hcd.le⟩⟩)
  have hright := hline (fun v => (b,v)) (0,1) c d (by fun_prop) (by
    intro v hv; exact hP ⟨⟨hab.le, le_rfl⟩, by simpa [uIcc_of_le hcd.le] using hv⟩)
  have htop := hline (fun u => (u,d)) (1,0) a b (by fun_prop) (by
    intro u hu; exact hP ⟨by simpa [uIcc_of_le hab.le] using hu, ⟨hcd.le, le_rfl⟩⟩)
  have hleft := hline (fun v => (a,v)) (0,1) c d (by fun_prop) (by
    intro v hv; exact hP ⟨⟨le_rfl, hab.le⟩, by simpa [uIcc_of_le hcd.le] using hv⟩)
  have hsum :
      (∫ u in a..b, ∑ i : Fin m, A i (u,c) (1,0)) +
        (∫ v in c..d, ∑ i : Fin m, A i (b,v) (0,1)) -
        (∫ u in a..b, ∑ i : Fin m, A i (u,d) (1,0)) -
        (∫ v in c..d, ∑ i : Fin m, A i (a,v) (0,1)) =
      ∫ u in a..b, ∫ v in c..d, ∑ i : Fin m, J i (u,v) := by
    rw [hbottom, hright, htop, hleft,
      iterated_finsetSum hab.le hcd.le (fun i => (hJ i).mono hP)]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact rectangle_stokes_of_contDiffOn_one (f i) (g i) hU (hf i) (hg i)
      a b c d hab hcd hP
  have hfeq (i : Fin m) (p : ℝ × ℝ) (hp : p ∈ U) (e : ℝ × ℝ) :
      fderiv ℝ (f i) p e = (fderiv ℝ F p e) i := by
    rw [fderiv_apply (((hF p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by norm_num)) i]
    rfl
  have hgeq (i : Fin m) (p : ℝ × ℝ) (hp : p ∈ U) (e : ℝ × ℝ) :
      fderiv ℝ (g i) p e = fderiv ℝ (α i) (F p) (fderiv ℝ F p e) := by
    rw [show g i = (α i) ∘ F from rfl,
      fderiv_comp p ((hα i).differentiable (by simp) (F p))
        (((hF p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))]
    rfl
  have hpoint (p : ℝ × ℝ) (hp : p ∈ U) (e : ℝ × ℝ) :
      (∑ i : Fin m, A i p e) = ∑ i : Fin m, α i (F p) * (fderiv ℝ F p e) i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [A, g, hfeq i p hp e]
  have hl (p : ℝ → ℝ × ℝ) (e : ℝ × ℝ) (s t : ℝ)
      (hmem : ∀ x ∈ uIcc s t, p x ∈ U) :
      (∫ x in s..t, ∑ i : Fin m, A i (p x) e) =
      ∫ x in s..t, ∑ i : Fin m, α i (F (p x)) * (fderiv ℝ F (p x) e) i := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hpoint _ (hmem x hx) e
  rw [hl (fun u => (u,c)) (1,0) a b (by
      intro u hu; exact hP ⟨by simpa [uIcc_of_le hab.le] using hu, ⟨le_rfl, hcd.le⟩⟩),
    hl (fun v => (b,v)) (0,1) c d (by
      intro v hv; exact hP ⟨⟨hab.le, le_rfl⟩, by simpa [uIcc_of_le hcd.le] using hv⟩),
    hl (fun u => (u,d)) (1,0) a b (by
      intro u hu; exact hP ⟨by simpa [uIcc_of_le hab.le] using hu, ⟨hcd.le, le_rfl⟩⟩),
    hl (fun v => (a,v)) (0,1) c d (by
      intro v hv; exact hP ⟨⟨le_rfl, hab.le⟩, by simpa [uIcc_of_le hcd.le] using hv⟩)] at hsum
  rw [hsum]
  apply intervalIntegral.integral_congr
  intro u hu
  apply intervalIntegral.integral_congr
  intro v hv
  have hp : (u,v) ∈ U := hP ⟨by simpa [uIcc_of_le hab.le] using hu,
    by simpa [uIcc_of_le hcd.le] using hv⟩
  apply Finset.sum_congr rfl
  intro i _
  simp only [J, hfeq i _ hp, hgeq i _ hp]

end QHTSmooth
