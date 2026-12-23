/-
# Rescaling a rectangle to a square (`RescaleStmt`)

Paper at c177b85: proof of the rectangle and square estimates, first sentence:
"rescale the compressed axes by reciprocal factors to obtain a square of side
`d₀ = √|U|`. The rescaling has unit Jacobian, and the two factors from
differentiating a test function cancel, so the coefficient is unchanged."

Alternate route: the paper replaced this argument by endpoint averaging at 34fa01a; Lean keeps it.

With `d = √(m₁ m₂)` and `μ = m₁ / d` (so `μ d = m₁`, `μ⁻¹ d = m₂`), the map
`T(x,y) = (μx, μ⁻¹y)` sends `[0,d]²` onto `[0,m₁] × [0,m₂]` and preserves
Lebesgue measure. Put `f' = f ∘ T`. A product test `h₁ ⊗ h₂` on the square
pulls back to the product test `h₁(μ⁻¹·) ⊗ h₂(μ·)` on the rectangle, whose
derivatives carry the factors `μ⁻¹` and `μ`; they cancel.
-/
import QHTSmooth.SquareEstimate.Steps

open Real MeasureTheory Set

namespace QHTSmooth

/-- `(x,y) ↦ (μx, μ⁻¹y)` preserves Lebesgue measure on `ℝ × ℝ` (unit Jacobian). -/
lemma measurePreserving_recipScale {μ : ℝ} (hμ : 0 < μ) :
    MeasurePreserving (fun p : ℝ × ℝ => (μ * p.1, μ⁻¹ * p.2)) volume volume := by
  have h1 : Measurable (fun x : ℝ => μ * x) := measurable_const_mul μ
  have h2 : Measurable (fun x : ℝ => μ⁻¹ * x) := measurable_const_mul μ⁻¹
  have hT : (fun p : ℝ × ℝ => (μ * p.1, μ⁻¹ * p.2)) = Prod.map (μ * ·) (μ⁻¹ * ·) := rfl
  rw [hT]
  refine ⟨h1.prodMap h2, ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ h1 h2,
    Real.map_volume_mul_left hμ.ne', Real.map_volume_mul_left (inv_ne_zero hμ.ne'),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
    inv_inv, abs_of_pos hμ, abs_of_pos (inv_pos.2 hμ), inv_mul_cancel₀ hμ.ne',
    ENNReal.ofReal_one, one_smul]

/-- The same map, as a measurable embedding. -/
lemma measurableEmbedding_recipScale {μ : ℝ} (hμ : 0 < μ) :
    MeasurableEmbedding (fun p : ℝ × ℝ => (μ * p.1, μ⁻¹ * p.2)) :=
  (Homeomorph.prodCongr (Homeomorph.mulLeft₀ μ hμ.ne')
    (Homeomorph.mulLeft₀ μ⁻¹ (inv_ne_zero hμ.ne'))).measurableEmbedding

/-- The preimage of `[0,m₁] × [0,m₂]` under `T` is the square `[0,d]²`. -/
lemma preimage_rect_recipScale {μ d m₁ m₂ : ℝ} (hμ : 0 < μ) (h₁ : μ * d = m₁)
    (h₂ : μ⁻¹ * d = m₂) :
    (fun p : ℝ × ℝ => (μ * p.1, μ⁻¹ * p.2)) ⁻¹' rect 0 m₁ 0 m₂ = rect 0 d 0 d := by
  have hμ' : 0 < μ⁻¹ := inv_pos.2 hμ
  ext ⟨x, y⟩
  simp only [rect, mem_preimage, mem_prod, mem_Icc, ← h₁, ← h₂]
  rw [mul_nonneg_iff_of_pos_left hμ, mul_nonneg_iff_of_pos_left hμ',
    mul_le_mul_iff_of_pos_left hμ, mul_le_mul_iff_of_pos_left hμ']

/-- Change of variables: an integral over `[0,m₁] × [0,m₂]` equals the integral
of the pulled-back integrand over `[0,d]²`. No integrability is needed. -/
lemma setIntegral_rect_recipScale {μ d m₁ m₂ : ℝ} (hμ : 0 < μ) (h₁ : μ * d = m₁)
    (h₂ : μ⁻¹ * d = m₂) (G : ℝ × ℝ → ℝ) :
    ∫ p in rect 0 m₁ 0 m₂, G p = ∫ q in rect 0 d 0 d, G (μ * q.1, μ⁻¹ * q.2) := by
  rw [← (measurePreserving_recipScale hμ).setIntegral_preimage_emb
    (measurableEmbedding_recipScale hμ) G, preimage_rect_recipScale hμ h₁ h₂]

/-- A test on `(0,d)`, precomposed with `x ↦ cx` (`c > 0`), is a test on `(0, c⁻¹d)`. -/
lemma IsTest.comp_mul {h : ℝ → ℝ} {d c : ℝ} (hc : 0 < c) (ht : IsTest h 0 d) :
    IsTest (fun x => h (c * x)) 0 (c⁻¹ * d) := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  obtain ⟨K, hK⟩ := ht.lipschitz
  obtain ⟨a', b', ha', hb', hz⟩ := ht.support
  refine ⟨⟨K * ‖c‖₊, hK.comp (lipschitzWith_smul c)⟩, fun x => ht.nonneg _,
    ⟨c⁻¹ * a', c⁻¹ * b', mul_pos hc' ha', mul_lt_mul_of_pos_left hb' hc', ?_⟩⟩
  intro x hx
  apply hz
  rintro ⟨hxa, hxb⟩
  apply hx
  have e : c⁻¹ * (c * x) = x := by field_simp
  exact ⟨e ▸ mul_le_mul_of_nonneg_left hxa hc'.le, e ▸ mul_le_mul_of_nonneg_left hxb hc'.le⟩

/-- **Reciprocal rescaling to a square** (`RescaleStmt`). -/
theorem rescale : RescaleStmt := by
  intro m₁ m₂ c ε θ' f hm₁ hm₂ hf hb hW
  have hm : 0 < m₁ * m₂ := mul_pos hm₁ hm₂
  have hd : 0 < sqrt (m₁ * m₂) := sqrt_pos.2 hm
  set d := sqrt (m₁ * m₂) with hd_def
  set μ := m₁ / d with hμ_def
  have hμ : 0 < μ := div_pos hm₁ hd
  have h₁ : μ * d = m₁ := div_mul_cancel₀ m₁ hd.ne'
  have h₂ : μ⁻¹ * d = m₂ := by
    have hdd : d * d = m₁ * m₂ := mul_self_sqrt hm.le
    rw [hμ_def, inv_div]
    field_simp
    linarith
  have e₁ : ∀ x : ℝ, μ⁻¹ * (μ * x) = x := fun x => by field_simp
  have e₂ : ∀ x : ℝ, μ * (μ⁻¹ * x) = x := fun x => by field_simp
  refine ⟨fun q => f (μ * q.1, μ⁻¹ * q.2), hf.comp (by fun_prop), ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hxd⟩, ⟨hy0, hyd⟩⟩
    apply hb
    refine ⟨⟨mul_nonneg hμ.le hx0, ?_⟩, ⟨mul_nonneg (inv_pos.2 hμ).le hy0, ?_⟩⟩
    · rw [← h₁]; exact mul_le_mul_of_nonneg_left hxd hμ.le
    · rw [← h₂]; exact mul_le_mul_of_nonneg_left hyd (inv_pos.2 hμ).le
  · intro k₁ k₂ hk₁ hk₂
    -- pull the square's tests back to the rectangle
    have ht₁ : IsTest (fun x => k₁ (μ⁻¹ * x)) 0 m₁ := by
      have := hk₁.comp_mul (inv_pos.2 hμ); rwa [inv_inv, h₁] at this
    have ht₂ : IsTest (fun x => k₂ (μ * x)) 0 m₂ := by
      have := hk₂.comp_mul hμ; rwa [h₂] at this
    have key := hW _ _ ht₁ ht₂
    have hd₁ : ∀ x, deriv (fun x => k₁ (μ⁻¹ * x)) x = μ⁻¹ * deriv k₁ (μ⁻¹ * x) :=
      fun x => deriv_comp_mul_left μ⁻¹ k₁ x
    have hd₂ : ∀ x, deriv (fun x => k₂ (μ * x)) x = μ * deriv k₂ (μ * x) :=
      fun x => deriv_comp_mul_left μ k₂ x
    simp only [hd₁, hd₂] at key
    rw [setIntegral_rect_recipScale hμ h₁ h₂, setIntegral_rect_recipScale hμ h₁ h₂] at key
    simp only [e₁, e₂] at key
    -- the factors `μ⁻¹` and `μ` from the chain rule cancel
    have hcancel : ∀ q : ℝ × ℝ,
        f (μ * q.1, μ⁻¹ * q.2) * (μ⁻¹ * deriv k₁ q.1 * (μ * deriv k₂ q.2)) =
          f (μ * q.1, μ⁻¹ * q.2) * (deriv k₁ q.1 * deriv k₂ q.2) :=
      fun q => by field_simp
    simp only [hcancel] at key
    exact key

end QHTSmooth
