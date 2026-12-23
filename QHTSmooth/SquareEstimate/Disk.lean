/-
# The disk estimate modulo geometry ((T1), P-12)

Paper: `QHT-Smooth/Notes/QHT_Smooth_Journal.tex` at 1ec3eb3, Theorem `thm:disk` and its proof in
§`sec:transfer`. Statement approved in `Notes/SquareEstimate.md` §17 (T1).

`DiskSquares R M` is a **named background hypothesis** (`AGENTS.md` §1.1), not an axiom: it says
what the paper's geometric lemmas supply for an immersed disk of radius `R` whose shape norm is at
most `M`. Lean proves the theorem from it. Lean does not check that an immersion satisfies it.

The proof is the paper's: `sin ω ≤ min {ω, π - ω}` turns `1/M ≤ sin ω` into the angle gap
`ε = 1/M`; `square_estimate` on the square of side `2L` gives `1/M ≤ C e^(-2αL)`; let `L ↑ R/2`.
-/
import QHTSmooth.SquareEstimate.Open
import QHTSmooth.SquareEstimate.OneSidedEA

open Real Set Filter Topology

namespace QHTSmooth

/-- Background (`lem:shape`, `lem:disk-square`, `lem:hazzidakis`; not proved in Lean): for every
`0 < L < R/2` there is a characteristic square of side `2L`, translated to `[0,2L]²`, with a
continuous angle in `(0,π)` that satisfies the signed rectangle identity and `sin ω ≥ 1/M`.

`R` and `M` are arbitrary real parameters. The intended reading is that `R` is the radius of the
intrinsic disk and `M` is a finite upper bound for the shape norm `‖S_Y‖` of an immersion `Y` of it,
sharpest for `M = M(Y) = sup ‖S_Y‖`. That reading is **not** part of the Lean statement: no disk,
metric or immersion appears here. The implication "`Y` is a `C²` isometric immersion with `K = -1`
and `M(Y) < ∞`, hence `DiskSquares R (M(Y))`" is proved only on paper, by the three lemmas above. -/
def DiskSquares (R M : ℝ) : Prop :=
  ∀ L, 0 < L → L < R / 2 → ∃ ω : ℝ × ℝ → ℝ,
    ContinuousOn ω (rect 0 (2 * L) 0 (2 * L)) ∧ RectIdentity ω (2 * L) (2 * L) ∧
    ∀ p ∈ rect 0 (2 * L) 0 (2 * L), 0 < ω p ∧ ω p < π ∧ 1 / M ≤ sin (ω p)

/-- **Theorem `thm:disk`, conditional on `DiskSquares`**: `M ≥ C⁻¹ e^(αR)`, with the constants
`CConst`, `alphaConst` of `square_estimate`. -/
theorem disk_estimate_of_squares {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (h : DiskSquares R M) :
    CConst⁻¹ * exp (alphaConst * R) ≤ M := by
  -- the square estimate at each `L < R/2`
  have hL : ∀ L ∈ Ioo 0 (R / 2), 1 / M ≤ CConst * exp (-alphaConst * (2 * L)) := by
    rintro L ⟨hL0, hL1⟩
    obtain ⟨ω, hcont, hH, hω⟩ := h L hL0 hL1
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ rect 0 (2 * L) 0 (2 * L) :=
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have hε' : 1 / M ≤ π / 2 := by
      linarith [(hω _ h0).2.2, sin_le_one (ω (0, 0)), pi_gt_three]
    refine square_estimate (by linarith) (by positivity) hε' hcont (fun p hp => ?_) hH
    obtain ⟨h1, h2, h3⟩ := hω p hp
    have h4 := sin_le h1.le
    have h5 := sin_le (x := π - ω p) (by linarith)
    rw [sin_pi_sub] at h5
    exact ⟨by linarith, by linarith⟩
  -- let `L ↑ R/2`
  have hlim : Tendsto (fun L => CConst * exp (-alphaConst * (2 * L))) (𝓝[<] (R / 2))
      (𝓝 (CConst * exp (-alphaConst * (2 * (R / 2))))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have hle := ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) hL)
  -- rearrange
  have hC : 0 < CConst := by linarith [constants_ok.1]
  rw [show -alphaConst * (2 * (R / 2)) = -(alphaConst * R) by ring, exp_neg,
    div_le_iff₀ hM] at hle
  rw [inv_mul_le_iff₀ hC]
  have hE := exp_pos (alphaConst * R)
  calc exp (alphaConst * R) = 1 * exp (alphaConst * R) := (one_mul _).symm
    _ ≤ CConst * (exp (alphaConst * R))⁻¹ * M * exp (alphaConst * R) :=
        mul_le_mul_of_nonneg_right hle hE.le
    _ = CConst * M := by field_simp

/-- **Theorem `thm:disk`, conditional on `DiskSquares`**, with the journal's endpoint-averaging
constants (`eq:constants`, QHT-Smooth bff427f, live TeX blob b4c34c2). -/
theorem disk_estimate_of_squares_ea {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (h : DiskSquares R M) :
    (2048 * π)⁻¹ * exp (log 2 * sqrt cTheta / (8 * sqrt 512) * R) ≤ M := by
  let C := 2048 * π
  let α := log 2 * sqrt cTheta / (8 * sqrt 512)
  change C⁻¹ * exp (α * R) ≤ M
  -- Apply the square estimate to each square of side `2 * L`.
  have hL : ∀ L ∈ Ioo 0 (R / 2), 1 / M ≤ C * exp (-(α * (2 * L))) := by
    rintro L ⟨hL0, hL1⟩
    obtain ⟨ω, hcont, hH, hω⟩ := h L hL0 hL1
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ rect 0 (2 * L) 0 (2 * L) :=
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have hε' : 1 / M ≤ π / 2 := by
      linarith [(hω _ h0).2.2, sin_le_one (ω (0, 0)), pi_gt_three]
    refine square_estimate_ea (by linarith) (by positivity) hε' hcont (fun p hp => ?_) hH
    obtain ⟨h1, h2, h3⟩ := hω p hp
    have h4 := sin_le h1.le
    have h5 := sin_le (x := π - ω p) (by linarith)
    rw [sin_pi_sub] at h5
    exact ⟨by linarith, by linarith⟩
  -- Let `L ↑ R/2`, using continuity of the exponential.
  have hlim : Tendsto (fun L => C * exp (-(α * (2 * L)))) (𝓝[<] (R / 2))
      (𝓝 (C * exp (-(α * (2 * (R / 2)))))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have hle := ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) hL)
  -- Rearrange using the positive constants and positive exponential.
  have hC : 0 < C := lt_trans zero_lt_one constants_ea_ok.1
  rw [show -(α * (2 * (R / 2))) = -(α * R) by ring, exp_neg,
    div_le_iff₀ hM] at hle
  rw [inv_mul_le_iff₀ hC]
  have hE := exp_pos (α * R)
  calc exp (α * R) = 1 * exp (α * R) := (one_mul _).symm
    _ ≤ C * (exp (α * R))⁻¹ * M * exp (α * R) :=
        mul_le_mul_of_nonneg_right hle hE.le
    _ = C * M := by field_simp

end QHTSmooth
