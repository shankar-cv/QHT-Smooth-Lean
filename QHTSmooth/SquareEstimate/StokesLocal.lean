import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A local extension for the C¹ Stokes problem

This is only the local-to-global regularity reduction. It does not assert Stokes.
The open neighborhood of the compact set is arbitrary; no global regularity of
the original function is assumed.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace QHTSmooth

/-- A function which is Cⁿ on an open neighborhood of a compact set has a
compactly supported global Cⁿ extension agreeing with it near that set.
In particular this preserves the actual first derivatives on the compact set. -/
theorem exists_contDiff_compact_extension
    {f : ℝ × ℝ → ℝ} {K U : Set (ℝ × ℝ)} {n : ℕ∞}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ n F ∧ HasCompactSupport F ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨L, hLc, hKL, hLV⟩ := exists_compact_between hK hVo hKV
  obtain ⟨φ, hφ, _, hφs, hφone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := n) hVo hLc.isClosed hLV
  have hφts : tsupport φ ⊆ U := by
    simpa only [tsupport, hφs] using hVU
  have hφc : HasCompactSupport φ := by
    simpa only [HasCompactSupport, tsupport, hφs] using hVc
  refine ⟨fun x => φ x * f x, ?_, hφc.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hφ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hφts hx)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · intro x hx
    filter_upwards [isOpen_interior.mem_nhds (hKL hx)] with y hy
    rw [(hφone y).mp (interior_subset hy), one_mul]

end QHTSmooth
