/-
# The doubling iteration ((S2), second half of P-11)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at 34fa01a, §2, `(eq:endpoint-step)` and
`(eq:endpoint-iteration)`. Statement approved in `Notes/SquareEstimate.md` §17 (S2).

Write `m = |S|` and let `cut S s r` be the point of `[0,s]` with mass `r m` of `S` to its left.
For `1/4 ≤ t < 1/2` let `Q_t` be the rectangle whose sides are
`[cut (1/2 - t), cut (1/2 + t)]` in each variable, and `I(t) = ∫_{Q_t} ρ`.

1. Between `Q_t` and `Q_{t+h}`, each of the four endpoint sets has measure `h mᵢ` (`real_inter_cut`).
2. `endpoint_averaging` with coefficient `≤ 1` gives `2 I(t) ≤ I(t+h)`.
3. Iterate from `t = 1/4` for `⌊1/(8h)⌋` steps; then `t ≤ 3/8` throughout.
4. The sides of `Q_{1/4}` are at least `mᵢ/2`, since `cumul` is `1`-Lipschitz.
-/
import QHTSmooth.SquareEstimate.Endpoint
import QHTSmooth.SquareEstimate.Quantile

open Real MeasureTheory Set

namespace QHTSmooth

/-- `|S ∩ [x,y]| = P(y) - P(x)` for `0 ≤ x ≤ y`. No measurability of `S` is needed. -/
lemma real_inter_Icc {S : Set ℝ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    volume.real (S ∩ Icc x y) = cumul S y - cumul S x := by
  have hadd := measureReal_inter_add_sdiff (μ := volume) (s := S ∩ Icc 0 y) (t := Iic x)
    measurableSet_Iic (volume_inter_Icc_ne_top S 0 y)
  have e1 : S ∩ Icc 0 y ∩ Iic x = S ∩ Icc 0 x := by
    ext z
    constructor
    · rintro ⟨⟨hz, h0, -⟩, h⟩; exact ⟨hz, h0, h⟩
    · rintro ⟨hz, h0, h⟩; exact ⟨⟨hz, h0, h.trans hxy⟩, h⟩
  have e2 : (S ∩ Icc 0 y) \ Iic x = S ∩ Ioc x y := by
    ext z
    constructor
    · rintro ⟨⟨hz, -, h⟩, h'⟩; exact ⟨hz, not_le.mp h', h⟩
    · rintro ⟨hz, h, h'⟩; exact ⟨⟨hz, hx.trans h.le, h'⟩, not_le.mpr h⟩
  have e3 : volume.real (S ∩ Icc x y) = volume.real (S ∩ Ioc x y) :=
    measureReal_congr (Filter.EventuallyEqSet.inter .rfl Ioc_ae_eq_Icc.symm)
  rw [e1, e2] at hadd
  rw [e3]
  unfold cumul
  linarith

/-! ## The cuts -/

/-- The cut at relative level `r`: the point of `[0,s]` with mass `r |S|` of `S` to its left. -/
noncomputable def cut (S : Set ℝ) (s r : ℝ) : ℝ := quantile S s (volume.real S * r)

section Cut

variable {S : Set ℝ} {s r r' : ℝ}

lemma cut_mem (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hr : r ≤ 1) : cut S s r ∈ Icc 0 s :=
  (quantile_mem hS hs (mul_le_of_le_one_right measureReal_nonneg hr)).1

lemma cut_le_cut (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hm : 0 < volume.real S)
    (hr : 0 < r) (hrr : r ≤ r') (hr' : r' < 1) : cut S s r ≤ cut S s r' :=
  monotoneOn_quantile hS hs
    ⟨mul_pos hm hr, mul_lt_of_lt_one_right hm (hrr.trans_lt hr')⟩
    ⟨mul_pos hm (hr.trans_le hrr), mul_lt_of_lt_one_right hm hr'⟩
    (mul_le_mul_of_nonneg_left hrr hm.le)

lemma cumul_cut (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hm : 0 < volume.real S)
    (hr : 0 < r) (hr' : r < 1) : cumul S (cut S s r) = volume.real S * r :=
  cumul_quantile hS hs (mul_pos hm hr) (mul_lt_of_lt_one_right hm hr').le

/-- The part of `S` between two cuts has mass proportional to the difference of levels. -/
lemma real_inter_cut (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hm : 0 < volume.real S)
    (hr : 0 < r) (hrr : r ≤ r') (hr' : r' < 1) :
    volume.real (S ∩ Icc (cut S s r) (cut S s r')) = (r' - r) * volume.real S := by
  rw [real_inter_Icc (cut_mem hS hs (hrr.trans hr'.le)).1 (cut_le_cut hS hs hm hr hrr hr'),
    cumul_cut hS hs hm (hr.trans_le hrr) hr', cumul_cut hS hs hm hr (hrr.trans_lt hr')]
  ring

/-- Two cuts are at least as far apart as the mass between them. -/
lemma le_cut_sub_cut (hS : S ⊆ Icc 0 s) (hs : 0 ≤ s) (hm : 0 < volume.real S)
    (hr : 0 < r) (hrr : r ≤ r') (hr' : r' < 1) :
    (r' - r) * volume.real S ≤ cut S s r' - cut S s r := by
  have h := cumul_le_add (S := S) (cut_le_cut hS hs hm hr hrr hr')
  rw [cumul_cut hS hs hm (hr.trans_le hrr) hr', cumul_cut hS hs hm hr (hrr.trans_lt hr')] at h
  linarith

end Cut

/-- A subset of `[0,s]` of positive measure forces `0 ≤ s`. -/
lemma nonneg_of_real_pos {S : Set ℝ} {s : ℝ} (hS : S ⊆ Icc 0 s) (hm : 0 < volume.real S) :
    0 ≤ s := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h] at hm
  · exact (hS hx).1.trans (hS hx).2

/-! ## The iteration -/

/-- **The doubling iteration** `(eq:endpoint-step)`, `(eq:endpoint-iteration)` (S2): if the
coefficient of `endpoint_averaging` with `δᵢ = h mᵢ` is at most `1`, some subrectangle with sides
at least `mᵢ/2` carries at most `2^(-⌊1/(8h)⌋)` of the mass of `Q`. -/
theorem endpoint_iteration {g ρ H J : ℝ × ℝ → ℝ} {s₁ s₂ A₀ B₀ m₁ m₂ h : ℝ} {S₁ S₂ : Set ℝ}
    (hgc : ContinuousOn g (rect 0 s₁ 0 s₂)) (hρc : ContinuousOn ρ (rect 0 s₁ 0 s₂))
    (hHc : ContinuousOn H (rect 0 s₁ 0 s₂)) (hJc : ContinuousOn J (rect 0 s₁ 0 s₂))
    (hg0 : ∀ p ∈ rect 0 s₁ 0 s₂, 0 ≤ g p) (hρ0 : ∀ p ∈ rect 0 s₁ 0 s₂, 0 ≤ ρ p)
    (hlaw : FluxLaw g ρ H J s₁ s₂)
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) (hS₁' : S₁ ⊆ Icc 0 s₁) (hS₂' : S₂ ⊆ Icc 0 s₂)
    (hA₀ : 0 < A₀) (hB₀ : 0 ≤ B₀)
    (hgρ : ∀ p ∈ S₁ ×ˢ S₂, g p ≤ A₀ * ρ p)
    (hHρ : ∀ p ∈ rect 0 s₁ 0 s₂, |H p| ≤ B₀ * ρ p)
    (hJρ : ∀ p ∈ rect 0 s₁ 0 s₂, |J p| ≤ B₀ * ρ p)
    (hm₁ : m₁ = volume.real S₁) (hm₂ : m₂ = volume.real S₂) (hm₁0 : 0 < m₁) (hm₂0 : 0 < m₂)
    (hh : 0 < h)
    (hcoef : A₀ / (h ^ 2 * m₁ * m₂) + B₀ / (h * m₁) + B₀ / (h * m₂) ≤ 1) :
    ∃ a₁ b₁ a₂ b₂, IsSubrect s₁ s₂ a₁ b₁ a₂ b₂ ∧ m₁ / 2 ≤ b₁ - a₁ ∧ m₂ / 2 ≤ b₂ - a₂ ∧
      2 ^ ⌊1 / (8 * h)⌋₊ * ∫ p in rect a₁ b₁ a₂ b₂, ρ p ≤ ∫ p in rect 0 s₁ 0 s₂, ρ p := by
  subst hm₁ hm₂
  have hs₁ := nonneg_of_real_pos hS₁' hm₁0
  have hs₂ := nonneg_of_real_pos hS₂' hm₂0
  have iρ : IntegrableOn ρ (rect 0 s₁ 0 s₂) :=
    hρc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  -- monotonicity of the mass
  have hmono : ∀ {R R' : Set (ℝ × ℝ)}, MeasurableSet R' → R ⊆ R' → R' ⊆ rect 0 s₁ 0 s₂ →
      ∫ p in R, ρ p ≤ ∫ p in R', ρ p := fun hR' hRR hRQ =>
    setIntegral_mono_set (iρ.mono_set hRQ)
      ((ae_restrict_iff' hR').mpr (.of_forall fun p hp => hρ0 p (hRQ hp))) (ae_le_of_subset hRR)
  -- the rectangles `Q_t`
  let R : ℝ → Set (ℝ × ℝ) := fun t =>
    rect (cut S₁ s₁ (1 / 2 - t)) (cut S₁ s₁ (1 / 2 + t))
      (cut S₂ s₂ (1 / 2 - t)) (cut S₂ s₂ (1 / 2 + t))
  have hsub : ∀ t, 0 ≤ t → t < 1 / 2 → IsSubrect s₁ s₂
      (cut S₁ s₁ (1 / 2 - t)) (cut S₁ s₁ (1 / 2 + t))
      (cut S₂ s₂ (1 / 2 - t)) (cut S₂ s₂ (1 / 2 + t)) := fun t h0 h1 =>
    ⟨(cut_mem hS₁' hs₁ (by linarith)).1,
      cut_le_cut hS₁' hs₁ hm₁0 (by linarith) (by linarith) (by linarith),
      (cut_mem hS₁' hs₁ (by linarith)).2, (cut_mem hS₂' hs₂ (by linarith)).1,
      cut_le_cut hS₂' hs₂ hm₂0 (by linarith) (by linarith) (by linarith),
      (cut_mem hS₂' hs₂ (by linarith)).2⟩
  -- one step
  have hstep : ∀ t, 0 ≤ t → t + h < 1 / 2 → 2 * ∫ p in R t, ρ p ≤ ∫ p in R (t + h), ρ p := by
    intro t h0 h1
    have l₁ := cut_le_cut hS₁' hs₁ hm₁0 (r := 1 / 2 - (t + h)) (r' := 1 / 2 - t)
      (by linarith) (by linarith) (by linarith)
    have u₁ := cut_le_cut hS₁' hs₁ hm₁0 (r := 1 / 2 + t) (r' := 1 / 2 + (t + h))
      (by linarith) (by linarith) (by linarith)
    have l₂ := cut_le_cut hS₂' hs₂ hm₂0 (r := 1 / 2 - (t + h)) (r' := 1 / 2 - t)
      (by linarith) (by linarith) (by linarith)
    have u₂ := cut_le_cut hS₂' hs₂ hm₂0 (r := 1 / 2 + t) (r' := 1 / 2 + (t + h))
      (by linarith) (by linarith) (by linarith)
    have hin := hsub t h0 (by linarith)
    have hout := hsub (t + h) (by linarith) h1
    have key := endpoint_averaging hgc hρc hHc hJc hg0 hρ0 hlaw hS₁ hS₂ hS₁' hS₂' hA₀ hB₀
      hgρ hHρ hJρ hout l₁ hin.2.1 u₁ l₂ hin.2.2.2.2.1 u₂ (mul_pos hh hm₁0) (mul_pos hh hm₂0)
      (by rw [real_inter_cut hS₁' hs₁ hm₁0 (by linarith) (by linarith) (by linarith)]; ring)
      (by rw [real_inter_cut hS₁' hs₁ hm₁0 (by linarith) (by linarith) (by linarith)]; ring)
      (by rw [real_inter_cut hS₂' hs₂ hm₂0 (by linarith) (by linarith) (by linarith)]; ring)
      (by rw [real_inter_cut hS₂' hs₂ hm₂0 (by linarith) (by linarith) (by linarith)]; ring)
    have hI : ∫ p in R t, ρ p ≤ ∫ p in R (t + h), ρ p :=
      hmono (measurableSet_rect _ _ _ _)
        (prod_mono (Icc_subset_Icc l₁ u₁) (Icc_subset_Icc l₂ u₂)) hout.subset
    rw [show h * volume.real S₁ * (h * volume.real S₂) =
      h ^ 2 * volume.real S₁ * volume.real S₂ by ring] at key
    have := key.trans (mul_le_of_le_one_left (sub_nonneg.mpr hI) hcoef)
    change ∫ p in R t, ρ p ≤ (∫ p in R (t + h), ρ p) - ∫ p in R t, ρ p at this
    linarith
  -- the iteration
  have hn : (⌊1 / (8 * h)⌋₊ : ℝ) * h ≤ 1 / 8 := by
    have := Nat.floor_le (show 0 ≤ 1 / (8 * h) by positivity)
    calc (⌊1 / (8 * h)⌋₊ : ℝ) * h ≤ 1 / (8 * h) * h := mul_le_mul_of_nonneg_right this hh.le
      _ = 1 / 8 := by field_simp
  have hiter : ∀ k : ℕ, (k : ℝ) * h ≤ 1 / 8 →
      2 ^ k * ∫ p in R (1 / 4), ρ p ≤ ∫ p in R (1 / 4 + k * h), ρ p := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have hk0 : (0 : ℝ) ≤ k * h := by positivity
      have h1 := ih (by linarith)
      have h2 := hstep (1 / 4 + k * h) (by linarith) (by linarith)
      rw [show 1 / 4 + ((k : ℝ) + 1) * h = 1 / 4 + k * h + h by ring, pow_succ]
      linarith
  refine ⟨_, _, _, _, hsub (1 / 4) (by norm_num) (by norm_num), ?_, ?_,
    (hiter _ hn).trans ?_⟩
  · have := le_cut_sub_cut hS₁' hs₁ hm₁0 (r := 1 / 2 - 1 / 4) (r' := 1 / 2 + 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have := le_cut_sub_cut hS₂' hs₂ hm₂0 (r := 1 / 2 - 1 / 4) (r' := 1 / 2 + 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have hnn : (0 : ℝ) ≤ ⌊1 / (8 * h)⌋₊ * h := by positivity
    exact hmono (measurableSet_rect _ _ _ _) (hsub _ (by linarith) (by linarith)).subset subset_rfl

end QHTSmooth
