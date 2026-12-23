import QHTSmooth.SquareEstimate.Defs

open Set MeasureTheory Filter
open scoped Topology

namespace QHTSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Fubini on a closed rectangle, in the interval-integral convention of the FTC.
omit [CompleteSpace E] in
private theorem rectangle_integral_eq_iterated (F : ℝ × ℝ → E) (hF : Continuous F)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ p in rect a b c d, F p) = ∫ x in a..b, ∫ y in c..d, F (x,y) := by
  have hint : IntegrableOn F (rect a b c d) := hF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (rect a b c d))
  rw [Measure.volume_eq_prod] at hint
  rw [rect, Measure.volume_eq_prod, setIntegral_prod F hint]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc]

-- Restrict to a compact box in the open chart, and extend its integrand by clamping.
-- Differentiate the rectangle law with respect to its first upper endpoint,
-- then differentiate the resulting slice identity in the second coordinate.
private theorem mixed_derivative_first (X F : ℝ × ℝ → E) (a b c d : ℝ)
    (hX : ContDiffOn ℝ 1 X (Ioo a b ×ˢ Ioo c d))
    (hF : ContinuousOn F (Ioo a b ×ˢ Ioo c d))
    (hrect : ∀ u₁ u₂ v₁ v₂, u₁ ∈ Ioo a b → u₂ ∈ Ioo a b →
      v₁ ∈ Ioo c d → v₂ ∈ Ioo c d → u₁ ≤ u₂ → v₁ ≤ v₂ →
      X (u₂,v₂) - X (u₁,v₂) - X (u₂,v₁) + X (u₁,v₁) =
        ∫ p in rect u₁ u₂ v₁ v₂, F p)
    {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo c d) :
    HasDerivAt (fun y => deriv (fun x => X (x,y)) u) (F (u,v)) v := by
  let l := (a + u) / 2
  let r := (u + b) / 2
  let m := (c + v) / 2
  let n := (v + d) / 2
  have hal : a < l := by dsimp [l]; linarith [hu.1]
  have hlu : l < u := by dsimp [l]; linarith [hu.1]
  have hur : u < r := by dsimp [r]; linarith [hu.2]
  have hrb : r < b := by dsimp [r]; linarith [hu.2]
  have hcm : c < m := by dsimp [m]; linarith [hv.1]
  have hmv : m < v := by dsimp [m]; linarith [hv.1]
  have hvn : v < n := by dsimp [n]; linarith [hv.2]
  have hnd : n < d := by dsimp [n]; linarith [hv.2]
  have hu_sub : Icc l r ⊆ Ioo a b := fun _ ht =>
    ⟨hal.trans_le ht.1, ht.2.trans_lt hrb⟩
  have hv_sub : Icc m n ⊆ Ioo c d := fun _ ht =>
    ⟨hcm.trans_le ht.1, ht.2.trans_lt hnd⟩
  let G : ℝ × ℝ → E := fun p => F (min (max l p.1) r, min (max m p.2) n)
  have hG : Continuous G := by
    apply hF.comp_continuous (by fun_prop)
    intro p
    exact ⟨hu_sub ⟨le_min (le_max_left _ _) (hlu.trans hur).le, min_le_right _ _⟩,
      hv_sub ⟨le_min (le_max_left _ _) (hmv.trans hvn).le, min_le_right _ _⟩⟩
  have hG_eq : ∀ p ∈ rect l r m n, G p = F p := by
    intro p hp
    simp [G, max_eq_right hp.1.1, min_eq_left hp.1.2,
      max_eq_right hp.2.1, min_eq_left hp.2.2]
  have hdiff (y : ℝ) (hy : y ∈ Icc m n) :
      DifferentiableAt ℝ (fun x => X (x,y)) u := by
    have hmem : (u,y) ∈ Ioo a b ×ˢ Ioo c d := ⟨hu, hv_sub hy⟩
    have hx := hX.differentiableOn_one.differentiableAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
    exact hx.comp u (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => (x,y)) u)
  have hslice (y : ℝ) (hy : y ∈ Icc m n) :
      deriv (fun x => X (x,y)) u =
        deriv (fun x => X (x,m)) u + ∫ t in m..y, G (u,t) := by
    have hm : m ∈ Icc m n := ⟨le_rfl, (hmv.trans hvn).le⟩
    have hrow : Continuous (fun x => ∫ t in m..y, G (x,t)) := by
      simp_rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]
      exact continuous_parametric_integral_of_continuous (f := fun x t => G (x,t))
        hG isCompact_Icc
    have heq : (fun x => X (x,y) - X (l,y) - X (x,m) + X (l,m)) =ᶠ[𝓝 u]
        (fun x => ∫ s in l..x, ∫ t in m..y, G (s,t)) := by
      filter_upwards [Icc_mem_nhds hlu hur] with x hx
      rw [hrect l x m y (hu_sub ⟨le_rfl, (hlu.trans hur).le⟩) (hu_sub hx)
        (hv_sub hm) (hv_sub hy) hx.1 hy.1, ← rectangle_integral_eq_iterated G hG hx.1 hy.1]
      apply setIntegral_congr_fun (isClosed_Icc.prod isClosed_Icc).measurableSet
      intro p hp
      exact (hG_eq p ⟨⟨hp.1.1, hp.1.2.trans hx.2⟩, ⟨hp.2.1, hp.2.2.trans hy.2⟩⟩).symm
    have hFTC := hrow.integral_hasStrictDerivAt l u
    have hleft := (((hdiff y hy).hasDerivAt.sub_const (X (l,y))).sub
      (hdiff m hm).hasDerivAt).add_const (X (l,m))
    have hval := (hFTC.hasDerivAt.congr_of_eventuallyEq heq).deriv.symm.trans hleft.deriv
    exact (sub_eq_iff_eq_add.mp hval.symm).trans (add_comm _ _)
  have hcol : Continuous (fun y => G (u,y)) := hG.comp (by fun_prop)
  have hFTC := (hcol.integral_hasStrictDerivAt m v).hasDerivAt
  have heq : (fun y => deriv (fun x => X (x,y)) u) =ᶠ[𝓝 v]
      (fun y => deriv (fun x => X (x,m)) u + ∫ t in m..y, G (u,t)) := by
    filter_upwards [Icc_mem_nhds hmv hvn] with y hy
    exact hslice y hy
  have h := (hFTC.const_add (deriv (fun x => X (x,m)) u)).congr_of_eventuallyEq heq
  rw [hG_eq (u,v) ⟨⟨hlu.le, hur.le⟩, ⟨hmv.le, hvn.le⟩⟩] at h
  exact h

/-- The thin-rectangle deduction in Appendix A.2 of the QHT-Smooth journal
(`app:chebyshev`, proof of `lem:chebyshev`; live TeX blob b4c34c2).
On an open product chart, a C¹ vector-valued map satisfying the rectangle
increment identity with a continuous integrand on every closed subrectangle
has both classical interior mixed derivatives, with the given continuous value. -/
theorem thin_rectangle_mixed_derivatives (X F : ℝ × ℝ → E) (a b c d : ℝ)
    (hX : ContDiffOn ℝ 1 X (Ioo a b ×ˢ Ioo c d))
    (hF : ContinuousOn F (Ioo a b ×ˢ Ioo c d))
    (hrect : ∀ u₁ u₂ v₁ v₂, u₁ ∈ Ioo a b → u₂ ∈ Ioo a b →
      v₁ ∈ Ioo c d → v₂ ∈ Ioo c d → u₁ ≤ u₂ → v₁ ≤ v₂ →
      X (u₂,v₂) - X (u₁,v₂) - X (u₂,v₁) + X (u₁,v₁) =
        ∫ p in rect u₁ u₂ v₁ v₂, F p) :
    (∀ u ∈ Ioo a b, ∀ v ∈ Ioo c d,
      HasDerivAt (fun y => deriv (fun x => X (x,y)) u) (F (u,v)) v ∧
      HasDerivAt (fun x => deriv (fun y => X (x,y)) v) (F (u,v)) u) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => deriv (fun x => X (x,y)) p.1) p.2)
      (Ioo a b ×ˢ Ioo c d) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => deriv (fun y => X (x,y)) p.2) p.1)
      (Ioo a b ×ˢ Ioo c d) := by
  let W : ℝ × ℝ → E := X ∘ Prod.swap
  let H : ℝ × ℝ → E := F ∘ Prod.swap
  have hswap : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Ioo c d ×ˢ Ioo a b) (Ioo a b ×ˢ Ioo c d) := fun _ hp => ⟨hp.2, hp.1⟩
  have hW : ContDiffOn ℝ 1 W (Ioo c d ×ˢ Ioo a b) :=
    hX.comp (by
      change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (p.2,p.1)) (Ioo c d ×ˢ Ioo a b)
      fun_prop) hswap
  have hH : ContinuousOn H (Ioo c d ×ˢ Ioo a b) :=
    hF.comp continuous_swap.continuousOn hswap
  have hrectW : ∀ u₁ u₂ v₁ v₂, u₁ ∈ Ioo c d → u₂ ∈ Ioo c d →
      v₁ ∈ Ioo a b → v₂ ∈ Ioo a b → u₁ ≤ u₂ → v₁ ≤ v₂ →
      W (u₂,v₂) - W (u₁,v₂) - W (u₂,v₁) + W (u₁,v₁) =
        ∫ p in rect u₁ u₂ v₁ v₂, H p := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv
    change X (v₂,u₂) - X (v₂,u₁) - X (v₁,u₂) + X (v₁,u₁) =
      ∫ p in rect u₁ u₂ v₁ v₂, F p.swap
    rw [rect, Measure.volume_eq_prod, setIntegral_prod_swap, ← Measure.volume_eq_prod,
      ← rect, ← hrect v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁ hu₂ hv hu]
    abel
  have hmixed (u : ℝ) (hu : u ∈ Ioo a b) (v : ℝ) (hv : v ∈ Ioo c d) :
      HasDerivAt (fun y => deriv (fun x => X (x,y)) u) (F (u,v)) v ∧
      HasDerivAt (fun x => deriv (fun y => X (x,y)) v) (F (u,v)) u :=
    ⟨mixed_derivative_first X F a b c d hX hF hrect hu hv,
      mixed_derivative_first W H c d a b hW hH hrectW hv hu⟩
  exact ⟨hmixed, hF.congr (fun p hp => (hmixed p.1 hp.1 p.2 hp.2).1.deriv),
    hF.congr (fun p hp => (hmixed p.1 hp.1 p.2 hp.2).2.deriv)⟩

end QHTSmooth
