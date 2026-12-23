/-
# The characteristic square estimate (Proposition `thm:square`)

The main theorems, proved **from the step statements in `Steps.lean`**, which
appear as explicit hypotheses. Lean checks that the steps fit together
exactly: hypotheses match, constants come out as in `(eq:constants)` (c177b85), and no
case is forgotten. No `sorry` and no axiom beyond Lean's standard three is
used in this file; `Audit.lean` confirms it.

Alternate route: these proofs follow the compression route of the paper at c177b85. The paper now
proves the same statements by endpoint averaging (34fa01a), with other constants.
-/
import QHTSmooth.SquareEstimate.Steps

open Real MeasureTheory Set

namespace QHTSmooth

/-- **Proposition `thm:one-sided`** (one-sided rectangle estimate), assuming
the four step statements of `Steps.lean` (all proved; see `Open.lean`). If
`ω : [0,s₁] × [0,s₂] → [ε, π - ε]` is continuous and `Δ_P ω ≥ w₀ ∫_P sin ω` on every
closed subrectangle, then
`ε ≤ C exp(-α √(w₀ s₁ s₂))`. -/
theorem one_sided_estimate_of_steps
    (hSel : ProductSelectionStmt) (hComp : CompressionStmt)
    (hResc : RescaleStmt) (hTest : TestIntegralStmt)
    {s₁ s₂ w₀ ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hw : 0 < w₀) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s₁ 0 s₂)) (hA : AngleIn ω s₁ s₂ ε)
    (hlaw : OneSidedLaw ω s₁ s₂ w₀) :
    ε ≤ CConst * exp (-(alphaConst * sqrt (w₀ * s₁ * s₂))) := by
  -- Step 1 (Lemma `lem:product`): select the product set `S₁ × S₂`.
  obtain ⟨g, S₁, S₂, hgc, hgA, hglaw, hK₁, hK₂, hsub₁, hsub₂, hm₁, hm₂, hgθ⟩ :=
    hSel s₁ s₂ w₀ ε ω hs₁ hs₂ hw hε hε' hcont hA hlaw
  have hm₁pos : 0 < (volume S₁).toReal :=
    lt_of_lt_of_le (div_pos hs₁ (by norm_num)) hm₁
  have hm₂pos : 0 < (volume S₂).toReal :=
    lt_of_lt_of_le (div_pos hs₂ (by norm_num)) hm₂
  -- Step 2 (`(eq:compressed-sine)` (c177b85)): compress to `(0,|S₁|) × (0,|S₂|)`.
  obtain ⟨f, hfm, hfb, hfW⟩ :=
    hComp s₁ s₂ w₀ ε g S₁ S₂ hs₁ hs₂ hw hε hε' hgc hgA hglaw hK₁ hK₂ hsub₁ hsub₂
      hm₁pos hm₂pos hgθ
  -- Step 3 (`(eq:weak)` (c177b85)): chord bound, proved in `Chord.lean`.
  have hlin := weak_linear_of_weak_sine hw hε hfm hfb hfW
  -- Step 4: rescale to a square of side `d = √(|S₁| |S₂|)`.
  obtain ⟨f', hf'm, hf'b, hf'W⟩ :=
    hResc _ _ (w₀ * cTheta) ε theta f hm₁pos hm₂pos hfm hfb hlin
  set m₁ := (volume S₁).toReal
  set m₂ := (volume S₂).toReal
  set d := sqrt (m₁ * m₂) with hd_def
  set c := w₀ * cTheta with hc_def
  have hd : 0 < d := sqrt_pos.2 (mul_pos hm₁pos hm₂pos)
  have hc : 0 < c := mul_pos hw cTheta_pos
  have ha : 0 < sqrt (c / 2) := sqrt_pos.2 (by positivity)
  -- Step 5 (Lemma `lem:test` (c177b85)): integral half (assumed) + algebra (proved).
  have hI := hTest d c ε theta f' hd hc hε hf'm hf'b hf'W (sqrt (c / 2)) (d / 4) rfl rfl
  have hεθ : ε ≤ theta := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ rect 0 d 0 d := ⟨⟨le_rfl, hd.le⟩, ⟨le_rfl, hd.le⟩⟩
    obtain ⟨h1, h2⟩ := hf'b _ h0
    linarith
  have hbound := test_bound_of_integral_ineq theta_pos.le ha (by positivity) hεθ hI
  -- Step 6 (`(eq:constants)` (c177b85)): compare exponents.
  have hexp := exponent_bound hs₁ hs₂ hw hm₁ hm₂
  calc ε ≤ theta * KTest * exp (-(sqrt (c / 2) * (d / 4)) / 2) := hbound
    _ ≤ theta * KTest * exp (-(alphaConst * sqrt (w₀ * s₁ * s₂))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos theta_pos KTest_pos).le
        apply exp_le_exp.2
        have : sqrt (c / 2) = sqrt (w₀ * cTheta / 2) := by rw [hc_def]
        rw [this]
        linarith
    _ = CConst * exp (-(alphaConst * sqrt (w₀ * s₁ * s₂))) := rfl

/-- **Proposition `thm:square`** (square estimate), assuming the four
step statements of `Steps.lean` (all proved; see `Open.lean`). There are absolute
constants `C > 1`, `α > 0`
(`CConst`, `alphaConst`, given explicitly by `(eq:constants)` (c177b85)) such that for
all `s > 0`, `0 < ε ≤ π/2`, and all continuous `ω : [0,s]² → [ε, π - ε]`
satisfying the signed rectangle identity `(eq:H)`, `ε ≤ C e^{-α s}`. -/
theorem square_estimate_of_steps
    (hSel : ProductSelectionStmt) (hComp : CompressionStmt)
    (hResc : RescaleStmt) (hTest : TestIntegralStmt)
    {s ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s 0 s)) (hA : AngleIn ω s s ε)
    (hH : RectIdentity ω s s) :
    ε ≤ CConst * exp (-alphaConst * s) := by
  have h := one_sided_estimate_of_steps hSel hComp hResc hTest hs hs one_pos hε hε'
    hcont hA (oneSidedLaw_of_rectIdentity hH)
  have hsq : sqrt (1 * s * s) = s := by rw [one_mul]; exact sqrt_mul_self hs.le
  rw [hsq] at h
  simpa [neg_mul] using h

/-- The constants are as advertised: `C > 1` and `α > 0`. -/
theorem constants_ok : 1 < CConst ∧ 0 < alphaConst := by
  refine ⟨?_, by unfold alphaConst; have := cTheta_pos; positivity⟩
  -- `C ≥ θ √e > (3·3/4)·1 > 1`, using `π > 3` and `√e ≥ 1`.
  have hθ : 2 < theta := by unfold theta; linarith [pi_gt_three]
  have hK : 1 ≤ KTest := by
    refine le_trans ?_ (le_max_left _ _)
    -- (`rw [← sqrt_one]` would also rewrite the `1` inside `exp 1`.)
    calc (1 : ℝ) = sqrt 1 := sqrt_one.symm
      _ ≤ sqrt (exp 1) := sqrt_le_sqrt (by linarith [exp_one_gt_two])
  unfold CConst
  nlinarith

end QHTSmooth
