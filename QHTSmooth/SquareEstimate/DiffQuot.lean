/-
# The one-sided law implies the weak inequality (piece (c′) of `CompressionStmt`)

If a bounded measurable `f` on `[0,m₁] × [0,m₂]` satisfies the one-sided rectangle law
`w₀ ∫_P sin f ≤ Δ_P f` on every closed subrectangle `P`, then `∂₁∂₂ f ≥ w₀ sin f` weakly,
tested against products of admissible tests (`WeakMixedIneq`).

Alternate route: the paper replaced this argument by endpoint averaging at 34fa01a; Lean keeps it.

The proof uses difference quotients, not a summation by parts. Write
`D_h ψ (x) = (ψ(x+h) - ψ(x))/h` and `Ψ = ψ₁ ⊗ ψ₂`.

1. Shifting the integration variable (translation invariance of Lebesgue measure on `ℝ²`)
   turns `h² ∫ f · D_hψ₁ ⊗ D_hψ₂` into `∫ Ψ(p) · Δ_{[x-h,x]×[y-h,y]} f`.
2. The law bounds this below by `w₀ ∫ Ψ(p) ∫_{[x-h,x]×[y-h,y]} sin f`, and one Fubini swap
   rewrites that as `w₀ h² ∫ sin f · A_hψ₁ ⊗ A_hψ₂`, where `A_h ψ(u) = h⁻¹ ∫_u^{u+h} ψ`.
3. As `h → 0⁺`: `D_h ψ → ψ'` almost everywhere (Rademacher) with `|D_h ψ| ≤ Lip ψ`, and
   `A_h ψ → ψ` everywhere (continuity). Dominated convergence on both sides.

No continuity of `f` is used, and no Lebesgue differentiation: `f` enters only through
integrals against continuous or Lipschitz weights.
-/
import QHTSmooth.SquareEstimate.Defs

open Real MeasureTheory Set Filter Topology

namespace QHTSmooth

/-- Forward difference quotient `D_h ψ (x) = (ψ(x+h) - ψ(x))/h`. -/
noncomputable def dq (ψ : ℝ → ℝ) (h x : ℝ) : ℝ := (ψ (x + h) - ψ x) / h

/-- Forward average `A_h ψ (x) = h⁻¹ ∫_x^{x+h} ψ`. -/
noncomputable def favg (ψ : ℝ → ℝ) (h x : ℝ) : ℝ := (∫ t in x..x + h, ψ t) / h

/-! ## Integrability of bounded functions supported in a set of finite measure -/

lemma integrable_of_bdd_of_supp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ} {K : Set X} {M : ℝ} (hF : AEStronglyMeasurable F μ) (hK : μ K ≠ ⊤)
    (hb : ∀ x, |F x| ≤ M) (hz : ∀ x, x ∉ K → F x = 0) : Integrable F μ := by
  have hon : IntegrableOn F K μ :=
    Measure.integrableOn_of_bounded hK hF (ae_of_all _ fun x => (hb x))
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp hon
  by_contra hxK
  exact hx (hz x hxK)

/-! ## One-dimensional facts about tests -/

section OneDim

variable {ψ : ℝ → ℝ} {a b : ℝ}

lemma test_zero_of_not_mem {a' b' : ℝ} (hz : ∀ x, x ∉ Icc a' b' → ψ x = 0) {x : ℝ}
    (hx : x ∉ Icc a' b') : ψ x = 0 := hz x hx

lemma test_bound (hc : Continuous ψ) {a' b' : ℝ} (hz : ∀ x, x ∉ Icc a' b' → ψ x = 0) :
    ∃ M, ∀ x, |ψ x| ≤ M := by
  have hcs : HasCompactSupport ψ :=
    HasCompactSupport.intro isCompact_Icc fun x hx => hz x hx
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩

lemma abs_dq_le {K : NNReal} (hK : LipschitzWith K ψ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |dq ψ h x| ≤ K := by
  have := hK.dist_le_mul (x + h) x
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at this
  rw [dq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact this

lemma dq_eq_zero {a' b' : ℝ} (hz : ∀ x, x ∉ Icc a' b' → ψ x = 0) {h x : ℝ} (hh : 0 < h)
    (hx : x ∉ Icc (a' - h) b') : dq ψ h x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  have h1 : x ∉ Icc a' b' := by
    simp only [mem_Icc, not_and_or, not_le]; rcases hx with hx | hx
    · left; linarith
    · right; exact hx
  have h2 : x + h ∉ Icc a' b' := by
    simp only [mem_Icc, not_and_or, not_le]; rcases hx with hx | hx
    · left; linarith
    · right; linarith
  rw [dq, hz x h1, hz _ h2, sub_zero, zero_div]

lemma deriv_eq_zero_of_not_mem {a' b' : ℝ} (hz : ∀ x, x ∉ Icc a' b' → ψ x = 0) {x : ℝ}
    (hx : x ∉ Icc a' b') : deriv ψ x = 0 := by
  have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using hz y hy
  rw [hev.deriv_eq, deriv_const]

lemma ae_tendsto_dq {K : NNReal} (hK : LipschitzWith K ψ) :
    ∀ᵐ x, Tendsto (fun h => dq ψ h x) (𝓝[>] 0) (𝓝 (deriv ψ x)) := by
  filter_upwards [hK.ae_differentiableAt_real] with x hx
  have := hx.hasDerivAt.tendsto_slope_zero_right
  refine this.congr fun h => ?_
  rw [dq, smul_eq_mul, div_eq_inv_mul]

lemma tendsto_favg (hc : Continuous ψ) (x : ℝ) :
    Tendsto (fun h => favg ψ h x) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have hd : HasDerivAt (fun u => ∫ t in x..u, ψ t) (ψ x) x :=
    (hc.integral_hasStrictDerivAt x x).hasDerivAt
  have := hd.tendsto_slope_zero_right
  refine this.congr fun h => ?_
  rw [favg, smul_eq_mul, intervalIntegral.integral_same, sub_zero, div_eq_inv_mul]

lemma abs_favg_le {M : ℝ} (hb : ∀ x, |ψ x| ≤ M) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |favg ψ h x| ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
    (C := M) (f := ψ) fun t _ => by simpa [Real.norm_eq_abs] using hb t
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh] at this
  rw [favg, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact this

lemma favg_eq_zero {a' b' : ℝ} (hz : ∀ x, x ∉ Icc a' b' → ψ x = 0) {h x : ℝ} (hh : 0 < h)
    (hx : x ∉ Icc (a' - h) b') : favg ψ h x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  have : ∫ t in x..x + h, ψ t = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t ?_
    simp only [mem_Ioc] at ht
    simp only [mem_Icc, not_and_or, not_le]
    rcases hx with hx | hx
    · left; linarith [ht.2]
    · right; linarith [ht.1]
  rw [favg, this, zero_div]

end OneDim

lemma continuous_dq {ψ : ℝ → ℝ} (hc : Continuous ψ) (h : ℝ) : Continuous (dq ψ h) := by
  unfold dq; fun_prop

/-! ## Two dimensions -/

section TwoDim

variable {f : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℝ}

lemma measurableSet_rect {u₁ u₂ v₁ v₂ : ℝ} : MeasurableSet (rect u₁ u₂ v₁ v₂) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma mem_cell_iff {p q : ℝ × ℝ} {h : ℝ} :
    q ∈ rect (p.1 - h) p.1 (p.2 - h) p.2 ↔ p ∈ rect q.1 (q.1 + h) q.2 (q.2 + h) := by
  simp only [rect, mem_prod, mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma prod_zero_of_not_mem {a₁ b₁ a₂ b₂ : ℝ} (hz₁ : ∀ x, x ∉ Icc a₁ b₁ → ψ₁ x = 0)
    (hz₂ : ∀ x, x ∉ Icc a₂ b₂ → ψ₂ x = 0) {p : ℝ × ℝ} (hp : p ∉ rect a₁ b₁ a₂ b₂) :
    ψ₁ p.1 * ψ₂ p.2 = 0 := by
  simp only [rect, mem_prod, not_and_or] at hp
  rcases hp with hp | hp
  · rw [hz₁ _ hp, zero_mul]
  · rw [hz₂ _ hp, mul_zero]

lemma hasCompactSupport_prod {a₁ b₁ a₂ b₂ : ℝ} (hz₁ : ∀ x, x ∉ Icc a₁ b₁ → ψ₁ x = 0)
    (hz₂ : ∀ x, x ∉ Icc a₂ b₂ → ψ₂ x = 0) :
    HasCompactSupport fun p : ℝ × ℝ => ψ₁ p.1 * ψ₂ p.2 :=
  HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) fun _ hp =>
    prod_zero_of_not_mem hz₁ hz₂ hp

/-- **Step 1 (translation).** `∫ f · Δ_hψ₁ ⊗ Δ_hψ₂ = ∫ (ψ₁ ⊗ ψ₂) · Δ_{[x-h,x]×[y-h,y]} f`,
where `Δ_hψ(x) = ψ(x+h) - ψ(x)`. -/
lemma integral_mul_diff_diff (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C)
    (hc₁ : Continuous ψ₁) (hc₂ : Continuous ψ₂) {a₁ b₁ a₂ b₂ : ℝ}
    (hz₁ : ∀ x, x ∉ Icc a₁ b₁ → ψ₁ x = 0) (hz₂ : ∀ x, x ∉ Icc a₂ b₂ → ψ₂ x = 0) (h : ℝ) :
    ∫ p : ℝ × ℝ, f p * ((ψ₁ (p.1 + h) - ψ₁ p.1) * (ψ₂ (p.2 + h) - ψ₂ p.2)) =
      ∫ p : ℝ × ℝ, ψ₁ p.1 * ψ₂ p.2 * incr f (p.1 - h) p.1 (p.2 - h) p.2 := by
  set Ψ : ℝ × ℝ → ℝ := fun p => ψ₁ p.1 * ψ₂ p.2 with hΨ
  have hΨc : Continuous Ψ := by rw [hΨ]; fun_prop
  have hΨi : Integrable Ψ := hΨc.integrable_of_hasCompactSupport (hasCompactSupport_prod hz₁ hz₂)
  have key : ∀ c : ℝ × ℝ, ∫ p, f p * Ψ (p + c) = ∫ p, f (p - c) * Ψ p := fun c => by
    rw [← integral_add_right_eq_self (fun p => f (p - c) * Ψ p) c]
    simp only [add_sub_cancel_right]
  have hi1 : ∀ c : ℝ × ℝ, Integrable (fun p => f p * Ψ (p + c)) := fun c =>
    (hΨi.comp_add_right c).bdd_mul hf.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hC p)
  have hi2 : ∀ c : ℝ × ℝ, Integrable (fun p => f (p - c) * Ψ p) := fun c =>
    hΨi.bdd_mul (hf.comp (measurable_id.sub_const c)).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hC (p - c))
  have e1 : (fun p : ℝ × ℝ => f p * ((ψ₁ (p.1 + h) - ψ₁ p.1) * (ψ₂ (p.2 + h) - ψ₂ p.2))) =
      fun p => f p * Ψ (p + (h, h)) - f p * Ψ (p + (h, 0)) - f p * Ψ (p + (0, h))
        + f p * Ψ (p + 0) := by
    funext p
    simp only [hΨ, Prod.fst_add, Prod.snd_add, add_zero]
    ring
  have hsplit : ∀ G₁ G₂ G₃ G₄ : ℝ × ℝ → ℝ, Integrable G₁ → Integrable G₂ → Integrable G₃ →
      Integrable G₄ → ∫ p, (G₁ p - G₂ p - G₃ p + G₄ p) =
        (∫ p, G₁ p) - (∫ p, G₂ p) - (∫ p, G₃ p) + ∫ p, G₄ p := by
    intro G₁ G₂ G₃ G₄ i1 i2 i3 i4
    rw [integral_add ?_ ?_, integral_sub ?_ ?_, integral_sub ?_ ?_]
    all_goals first | exact i1 | exact i2 | exact i3 | exact i4 | exact i1.sub i2 | exact (i1.sub i2).sub i3
  rw [e1, hsplit _ _ _ _ (hi1 _) (hi1 _) (hi1 _) (hi1 _), key, key, key, key,
    ← hsplit _ _ _ _ (hi2 (h, h)) (hi2 (h, 0)) (hi2 (0, h)) (hi2 0)]
  congr 1
  funext p
  obtain ⟨x, y⟩ := p
  simp only [hΨ, incr, Prod.mk_sub_mk, sub_zero]
  ring

/-- **Step 2 (Fubini).** `∫ (ψ₁ ⊗ ψ₂)(p) ∫_{[x-h,x]×[y-h,y]} sin f
= ∫ sin f(q) (∫_{q₁}^{q₁+h} ψ₁)(∫_{q₂}^{q₂+h} ψ₂)`, and the left integrand is integrable. -/
lemma integral_cell_swap (hf : Measurable f) (hc₁ : Continuous ψ₁) (hc₂ : Continuous ψ₂)
    {a₁ b₁ a₂ b₂ : ℝ} (hz₁ : ∀ x, x ∉ Icc a₁ b₁ → ψ₁ x = 0)
    (hz₂ : ∀ x, x ∉ Icc a₂ b₂ → ψ₂ x = 0) {h : ℝ} (hh : 0 < h) :
    Integrable (fun p : ℝ × ℝ =>
        ψ₁ p.1 * ψ₂ p.2 * ∫ q in rect (p.1 - h) p.1 (p.2 - h) p.2, sin (f q)) ∧
    ∫ p : ℝ × ℝ, ψ₁ p.1 * ψ₂ p.2 * ∫ q in rect (p.1 - h) p.1 (p.2 - h) p.2, sin (f q) =
      ∫ q : ℝ × ℝ, sin (f q) * ((∫ t in q.1..q.1 + h, ψ₁ t) * ∫ t in q.2..q.2 + h, ψ₂ t) := by
  set Ψ : ℝ × ℝ → ℝ := fun p => ψ₁ p.1 * ψ₂ p.2 with hΨ
  have hΨc : Continuous Ψ := by rw [hΨ]; fun_prop
  obtain ⟨MΨ, hMΨ'⟩ := (hasCompactSupport_prod hz₁ hz₂).exists_bound_of_continuous hΨc
  have hMΨ : ∀ x, |Ψ x| ≤ MΨ := fun x => by rw [← Real.norm_eq_abs]; exact hMΨ' x
  set T : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.2 ∈ rect (z.1.1 - h) z.1.1 (z.1.2 - h) z.1.2}
  have hT : MeasurableSet T := by
    have : T = {z | z.1.1 - h ≤ z.2.1} ∩ {z | z.2.1 ≤ z.1.1} ∩ {z | z.1.2 - h ≤ z.2.2} ∩
        {z | z.2.2 ≤ z.1.2} := by
      ext z; simp only [T, rect, mem_prod, mem_Icc, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [this]
    refine (((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
      (measurableSet_le ?_ ?_)).inter (measurableSet_le ?_ ?_) <;> fun_prop
  set F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := T.indicator fun z => Ψ z.1 * sin (f z.2)
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ hT
    exact (hΨc.measurable.comp measurable_fst).mul
      (Real.measurable_sin.comp (hf.comp measurable_snd))
  have hFi : Integrable F (volume.prod volume) := by
    refine integrable_of_bdd_of_supp (K := rect a₁ b₁ a₂ b₂ ×ˢ rect (a₁ - h) b₁ (a₂ - h) b₂)
      (M := MΨ) hFm.aestronglyMeasurable ?_ (fun z => ?_) (fun z hz => ?_)
    · exact ((isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne
    · simp only [F, indicator]
      split_ifs
      · rw [abs_mul]
        calc |Ψ z.1| * |sin (f z.2)| ≤ |Ψ z.1| * 1 :=
              mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
          _ ≤ MΨ := by rw [mul_one]; exact hMΨ z.1
      · exact (abs_zero (α := ℝ)).le.trans ((abs_nonneg _).trans (hMΨ z.1))
    · simp only [F, indicator]
      split_ifs with hzT
      · by_cases h1 : z.1 ∈ rect a₁ b₁ a₂ b₂
        · exfalso; apply hz; refine ⟨h1, ?_⟩
          simp only [T, rect, mem_prod, mem_Icc, mem_ofPred_eq] at hzT h1 ⊢
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · rw [show Ψ z.1 = 0 from prod_zero_of_not_mem hz₁ hz₂ h1, zero_mul]
      · rfl
  -- the two iterated integrals
  have hin1 : ∀ p : ℝ × ℝ, ∫ q, F (p, q) =
      Ψ p * ∫ q in rect (p.1 - h) p.1 (p.2 - h) p.2, sin (f q) := fun p => by
    have : (fun q => F (p, q)) =
        (rect (p.1 - h) p.1 (p.2 - h) p.2).indicator fun q => Ψ p * sin (f q) := by
      funext q; rfl
    rw [this, integral_indicator measurableSet_rect, integral_const_mul]
  have hin2 : ∀ q : ℝ × ℝ, ∫ p, F (p, q) =
      sin (f q) * ((∫ t in q.1..q.1 + h, ψ₁ t) * ∫ t in q.2..q.2 + h, ψ₂ t) := fun q => by
    have : (fun p => F (p, q)) =
        (rect q.1 (q.1 + h) q.2 (q.2 + h)).indicator fun p => sin (f q) * Ψ p := by
      funext p
      simp only [F, indicator]
      split_ifs with h1 h2 h2
      · exact mul_comm _ _
      · exact absurd (mem_cell_iff.mp h1) h2
      · exact absurd (mem_cell_iff.mpr h2) h1
      · rfl
    rw [this, integral_indicator measurableSet_rect, integral_const_mul,
      Measure.volume_eq_prod, rect, setIntegral_prod_mul,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  have hint := hFi.integral_prod_left
  refine ⟨?_, ?_⟩
  · refine hint.congr (ae_of_all _ fun p => ?_)
    exact hin1 p
  · have hsw := integral_integral_swap (f := fun p q => F (p, q)) hFi
    simp only [hin1, hin2] at hsw
    exact hsw

end TwoDim

/-- **Piece (c′) of `CompressionStmt`.** A bounded measurable `f` satisfying the one-sided
rectangle law on `[0,m₁] × [0,m₂]` satisfies `∂₁∂₂ f ≥ w₀ sin f` weakly. -/
theorem weakMixedIneq_of_oneSidedLaw {f : ℝ × ℝ → ℝ} {m₁ m₂ w₀ C : ℝ}
    (hf : Measurable f) (hC : ∀ p, |f p| ≤ C) (hL : OneSidedLaw f m₁ m₂ w₀) :
    WeakMixedIneq f (fun p => w₀ * sin (f p)) m₁ m₂ := by
  intro ψ₁ ψ₂ h₁ h₂
  obtain ⟨⟨K₁, hK₁⟩, hn₁, a₁, b₁, ha₁, hb₁, hz₁⟩ := h₁
  obtain ⟨⟨K₂, hK₂⟩, hn₂, a₂, b₂, ha₂, hb₂, hz₂⟩ := h₂
  have hc₁ := hK₁.continuous
  have hc₂ := hK₂.continuous
  obtain ⟨M₁, hM₁⟩ := test_bound hc₁ hz₁
  obtain ⟨M₂, hM₂⟩ := test_bound hc₂ hz₂
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set δ := min a₁ a₂ with hδdef
  have hδ : 0 < δ := lt_min ha₁ ha₂
  set B := rect (a₁ - δ) b₁ (a₂ - δ) b₂ with hBdef
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hBf : volume B ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  -- outside `B`, the shifted tests vanish (for `0 < h < δ`)
  have hout : ∀ h, 0 < h → h < δ → ∀ p : ℝ × ℝ, p ∉ B →
      p.1 ∉ Icc (a₁ - h) b₁ ∨ p.2 ∉ Icc (a₂ - h) b₂ := by
    intro h hh hhδ p hp
    have h1 : a₁ - δ ≤ a₁ - h := by linarith [min_le_left a₁ a₂]
    have h2 : a₂ - δ ≤ a₂ - h := by linarith [min_le_right a₁ a₂]
    simp only [hBdef, rect, mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · left; exact fun hx => hp ⟨h1.trans hx.1, hx.2⟩
    · right; exact fun hx => hp ⟨h2.trans hx.1, hx.2⟩
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have bound_int : ∀ c : ℝ, Integrable (B.indicator fun _ => c) :=
    fun c => integrable_of_bdd_of_supp (K := B) (M := |c|)
      (measurable_const.indicator hBm).aestronglyMeasurable hBf
      (fun p => by simp only [indicator]; split_ifs <;> simp)
      (fun p hp => indicator_of_notMem hp _)
  -- the left side: `∫ f · D_hψ₁ ⊗ D_hψ₂ → ∫ f · ψ₁' ⊗ ψ₂'`
  have hA : Tendsto (fun h => ∫ p, f p * (dq ψ₁ h p.1 * dq ψ₂ h p.2)) (𝓝[>] 0)
      (𝓝 (∫ p, f p * (deriv ψ₁ p.1 * deriv ψ₂ p.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (B.indicator fun _ => C * (K₁ * K₂)) ?_ ?_ (bound_int _) ?_
    · refine Eventually.of_forall fun h => ?_
      exact (hf.mul (((continuous_dq hc₁ h).measurable.comp measurable_fst).mul
        ((continuous_dq hc₂ h).measurable.comp measurable_snd))).aestronglyMeasurable
    · filter_upwards [hev] with h hh
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ B
      · rw [indicator_of_mem hp, abs_mul, abs_mul]
        exact mul_le_mul (hC p) (mul_le_mul (abs_dq_le hK₁ hh.1 _) (abs_dq_le hK₂ hh.1 _)
          (abs_nonneg _) K₁.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
      · rw [indicator_of_notMem hp]
        rcases hout h hh.1 hh.2 p hp with h1 | h1
        · rw [dq_eq_zero hz₁ hh.1 h1]; simp
        · rw [dq_eq_zero hz₂ hh.1 h1]; simp
    · have e1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae (ae_tendsto_dq hK₁)
      have e2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae (ae_tendsto_dq hK₂)
      rw [Measure.volume_eq_prod]
      filter_upwards [e1, e2] with p hp1 hp2
      exact (hp1.mul hp2).const_mul (f p)
  -- the right side: `w₀ ∫ sin f · A_hψ₁ ⊗ A_hψ₂ → w₀ ∫ sin f · ψ₁ ⊗ ψ₂`
  have hB : Tendsto (fun h => ∫ q, w₀ * sin (f q) * (favg ψ₁ h q.1 * favg ψ₂ h q.2)) (𝓝[>] 0)
      (𝓝 (∫ q, w₀ * sin (f q) * (ψ₁ q.1 * ψ₂ q.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (B.indicator fun _ => |w₀| * (M₁ * M₂)) ?_ ?_ (bound_int _) ?_
    · refine Eventually.of_forall fun h => ?_
      have hm : ∀ ψ : ℝ → ℝ, Continuous ψ → Measurable (favg ψ h) := fun ψ hc => by
        unfold favg
        have : Continuous fun x => ∫ t in x..x + h, ψ t := by
          have hp : Continuous fun x => ∫ t in (0 : ℝ)..x, ψ t :=
            continuous_iff_continuousAt.2 fun u =>
              (hc.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
          have hadd : Continuous fun x : ℝ => x + h := by fun_prop
          refine ((hp.comp hadd).sub hp).congr fun x => ?_
          simp only [Function.comp, Pi.sub_apply]
          rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
            (hc.intervalIntegrable _ _)]
        exact (this.div_const h).measurable
      exact ((measurable_const.mul (Real.measurable_sin.comp hf)).mul
        (((hm _ hc₁).comp measurable_fst).mul ((hm _ hc₂).comp measurable_snd))).aestronglyMeasurable
    · filter_upwards [hev] with h hh
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ B
      · rw [indicator_of_mem hp, abs_mul, abs_mul, abs_mul]
        have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
        refine mul_le_mul ?_ (mul_le_mul (abs_favg_le hM₁ hh.1 _) (abs_favg_le hM₂ hh.1 _)
          (abs_nonneg _) hM₁0) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      · rw [indicator_of_notMem hp]
        rcases hout h hh.1 hh.2 p hp with h1 | h1
        · rw [favg_eq_zero hz₁ hh.1 h1]; simp
        · rw [favg_eq_zero hz₂ hh.1 h1]; simp
    · refine ae_of_all _ fun q => ?_
      exact ((tendsto_favg hc₁ q.1).mul (tendsto_favg hc₂ q.2)).const_mul (w₀ * sin (f q))
  -- comparison for each small `h`
  have hcmp : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∫ q, w₀ * sin (f q) * (favg ψ₁ h q.1 * favg ψ₂ h q.2) ≤
        ∫ p, f p * (dq ψ₁ h p.1 * dq ψ₂ h p.2) := by
    filter_upwards [hev] with h hh
    have hh0 := hh.1
    have hh2 : 0 < h ^ 2 := by positivity
    obtain ⟨hIi, hIe⟩ := integral_cell_swap hf hc₁ hc₂ hz₁ hz₂ hh0
    have eA : ∫ p, f p * (dq ψ₁ h p.1 * dq ψ₂ h p.2) =
        (∫ p : ℝ × ℝ, ψ₁ p.1 * ψ₂ p.2 * incr f (p.1 - h) p.1 (p.2 - h) p.2) / h ^ 2 := by
      rw [← integral_mul_diff_diff hf hC hc₁ hc₂ hz₁ hz₂ h, ← integral_div]
      congr 1; funext p; simp only [dq]; field_simp
    have eB : ∫ q, w₀ * sin (f q) * (favg ψ₁ h q.1 * favg ψ₂ h q.2) =
        (∫ p : ℝ × ℝ, w₀ * (ψ₁ p.1 * ψ₂ p.2 * ∫ q in rect (p.1 - h) p.1 (p.2 - h) p.2, sin (f q)))
          / h ^ 2 := by
      rw [integral_const_mul, hIe, ← integral_const_mul, ← integral_div]
      congr 1; funext q; simp only [favg]; field_simp
    rw [eA, eB]
    refine div_le_div_of_nonneg_right ?_ hh2.le
    refine integral_mono (hIi.const_mul w₀) ?_ fun p => ?_
    · refine integrable_of_bdd_of_supp (K := rect a₁ b₁ a₂ b₂) (M := M₁ * M₂ * (4 * C)) ?_
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (fun p => ?_) (fun p hp => ?_)
      · unfold incr
        have : Measurable fun p : ℝ × ℝ => ψ₁ p.1 * ψ₂ p.2 := by
          have := hc₁.measurable; have := hc₂.measurable; fun_prop
        exact (this.mul (((hf.sub (hf.comp (by fun_prop))).sub (hf.comp (by fun_prop))).add
          (hf.comp (by fun_prop)))).aestronglyMeasurable
      · rw [abs_mul, abs_mul]
        have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
        refine mul_le_mul (mul_le_mul (hM₁ _) (hM₂ _) (abs_nonneg _) hM₁0) ?_ (abs_nonneg _)
          (mul_nonneg hM₁0 ((abs_nonneg _).trans (hM₂ 0)))
        unfold incr
        have := hC (p.1, p.2); have := hC (p.1 - h, p.2); have := hC (p.1, p.2 - h)
        have := hC (p.1 - h, p.2 - h)
        calc _ ≤ |f (p.1, p.2)| + |f (p.1 - h, p.2)| + |f (p.1, p.2 - h)|
              + |f (p.1 - h, p.2 - h)| := by
                refine (abs_add_le _ _).trans ?_
                gcongr
                refine (abs_sub _ _).trans ?_
                gcongr
                exact abs_sub _ _
          _ ≤ 4 * C := by linarith
      · rw [prod_zero_of_not_mem hz₁ hz₂ hp, zero_mul]
    · -- pointwise: the law on the cell `[x-h,x] × [y-h,y]`
      by_cases hp : p ∈ rect a₁ b₁ a₂ b₂
      · have hp' := hp
        simp only [rect, mem_prod, mem_Icc] at hp'
        have hsub : IsSubrect m₁ m₂ (p.1 - h) p.1 (p.2 - h) p.2 :=
          ⟨by linarith [min_le_left a₁ a₂, hh.2], by linarith, by linarith,
            by linarith [min_le_right a₁ a₂, hh.2], by linarith, by linarith⟩
        have hlaw := hL _ _ _ _ hsub
        have hΨ0 : 0 ≤ ψ₁ p.1 * ψ₂ p.2 := mul_nonneg (hn₁ _) (hn₂ _)
        calc w₀ * (ψ₁ p.1 * ψ₂ p.2 * ∫ q in rect (p.1 - h) p.1 (p.2 - h) p.2, sin (f q))
            = ψ₁ p.1 * ψ₂ p.2 * (w₀ * ∫ q in rect (p.1 - h) p.1 (p.2 - h) p.2, sin (f q)) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlaw hΨ0
      · rw [prod_zero_of_not_mem hz₁ hz₂ hp]; simp
  have hlim := le_of_tendsto_of_tendsto hB hA hcmp
  -- back to integrals over the rectangle
  have hsub₁ : ∀ x, x ∉ Icc 0 m₁ → x ∉ Icc a₁ b₁ := fun x hx hx' =>
    hx ⟨ha₁.le.trans hx'.1, hx'.2.trans hb₁.le⟩
  have hsub₂ : ∀ x, x ∉ Icc 0 m₂ → x ∉ Icc a₂ b₂ := fun x hx hx' =>
    hx ⟨ha₂.le.trans hx'.1, hx'.2.trans hb₂.le⟩
  show ∫ p in rect 0 m₁ 0 m₂, w₀ * sin (f p) * (ψ₁ p.1 * ψ₂ p.2) ≤
    ∫ p in rect 0 m₁ 0 m₂, f p * (deriv ψ₁ p.1 * deriv ψ₂ p.2)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_]
  · exact hlim
  · simp only [rect, mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [deriv_eq_zero_of_not_mem hz₁ (hsub₁ _ hp)]; simp
    · rw [deriv_eq_zero_of_not_mem hz₂ (hsub₂ _ hp)]; simp
  · simp only [rect, mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [hz₁ _ (hsub₁ _ hp)]; simp
    · rw [hz₂ _ (hsub₂ _ hp)]; simp

end QHTSmooth
