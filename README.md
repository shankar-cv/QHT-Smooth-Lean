# QHT-Smooth — Lean 4 Formalization

[![arXiv:2612.40212](https://img.shields.io/badge/arXiv-2612.40212-b31b1b.svg)](https://arxiv.org/abs/2612.40212)
[![Archival DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25576186-blue)](https://doi.org/10.5281/zenodo.25576186)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-4a6fa5.svg)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)

Companion Lean 4 formalization to Shankar C. Venkataramani,
*Exponential growth of peak curvature for $C^2$ isometric immersions of hyperbolic disks*
([arXiv:2612.40212](https://arxiv.org/abs/2612.40212)).

By Hilbert's theorem, the entire hyperbolic plane admits no $C^2$ isometric immersion into
$\mathbb{R}^3$. Quantitatively, this paper proves that for any $C^2$ isometric immersion
$Y : D(R) \to \mathbb{R}^3$ of an open radius-$R$ hyperbolic disk ($K = -1$), the peak principal
curvature satisfies $M(Y) \ge C^{-1} e^{\alpha R}$—matching the exponential rate of Minding's
bobbin—and proves an analogous exponential bound for variable curvature $K = -k^2 \le -\kappa^2 < 0$.
This repository formally verifies the **analytical core** of the paper: the endpoint-averaging
estimates on characteristic rectangles, the deductions of the disk bounds from explicit
characteristic-square hypotheses, $C^1$ pullback Stokes on closed rectangles, and the
low-regularity mixed-derivative deduction in Appendix A.2.

All Lean sources are byte-for-byte identical to archival release
[`v1.0.0`](https://github.com/shankar-cv/QHT-Smooth-Lean/releases/tag/v1.0.0)
(`doi:10.5281/zenodo.25576186`).

---

## Main Theorems in Lean

These are the exact, verbatim statements checked by Lean (50 named declarations audited in
[`Audit.lean`](QHTSmooth/SquareEstimate/Audit.lean), using only `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorry`):

**Proposition 2.1 (Constant-curvature square estimate — proved unconditionally)** —
[`OneSidedEA.lean#L155`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L155)
```lean
theorem square_estimate_ea {s ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s 0 s)) (hA : AngleIn ω s s ε)
    (hH : RectIdentity ω s s) :
    ε ≤ 2048 * π * exp (-(log 2 * sqrt cTheta / (8 * sqrt 512) * s))
```

**Theorem 1 (Constant-curvature disk estimate — conditional on `DiskSquares`)** —
[`Disk.lean#L72`](QHTSmooth/SquareEstimate/Disk.lean#L72)
```lean
theorem disk_estimate_of_squares_ea {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (h : DiskSquares R M) :
    (2048 * π)⁻¹ * exp (log 2 * sqrt cTheta / (8 * sqrt 512) * R) ≤ M
```

**Theorem 2 (Variable-curvature exponential bound — conditional on `VCSquare`)** —
[`VCExp.lean#L199`](QHTSmooth/SquareEstimate/VCExp.lean#L199)
```lean
theorem vc_exp_of_square {R κ L M : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 < M)
    (hQ : ∃ ω ψ H J, VCSquare (vcScale R L / 4) κ L M ω ψ H J) :
    exp (log 2 / 2 ^ 15 * κ * vcScale R L) / 2 ≤ M / κ
```

Here `cTheta = sin (3π/4) / (3π/4)` (so $C = 2048\pi > 1$ and $\alpha = \frac{(\log 2)\sqrt{c_\theta}}{8\sqrt{512}} > 0$ are verified in [`constants_ea_ok`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L145)), and `vcScale R L` is $\frac{1}{8}\min\{R, L^{-1}\}$ (or $R/8$ when $L = 0$). The explicit geometric hypotheses `DiskSquares` and `VCSquare` are ordinary Lean propositions passed as arguments—never axioms—and the geometry supplying them is not (yet) formalized in Lean (spelled out in plain math in [COVERAGE.md](COVERAGE.md)).

---

## Proof Dependency Graph

Solid boxes are **proved in Lean** (no `sorry`, standard axioms only); dashed boxes are
**paper-supplied geometric hypotheses** passed explicitly to the conditional theorems.

```mermaid
flowchart TD
    classDef proved fill:#e8f4ea,stroke:#2e7d32,stroke-width:1.5px,color:#1b4332
    classDef paper fill:#fff8e1,stroke:#b78103,stroke-width:1.5px,stroke-dasharray:5 5,color:#5c4000

    subgraph CC["Constant Curvature (K = -1)"]
        L23["Lemma 2.3: productSelection_of_incr_ge"]:::proved
        L24["Lemma 2.4: endpoint_averaging"]:::proved
        IT["Sec 2.3: endpoint_iteration"]:::proved
        P22["Prop 2.2: one_sided_estimate_ea"]:::proved
        P21["Prop 2.1: square_estimate_ea"]:::proved
        DS["Paper input: DiskSquares (Lem 3.4-3.6)"]:::paper
        T1["Theorem 1: disk_estimate_of_squares_ea"]:::proved

        L24 --> IT
        L23 --> P22
        IT --> P22
        P22 --> P21
        P21 --> T1
        DS -.-> T1
    end

    subgraph VC["Variable Curvature (K = -k^2)"]
        VS["Paper input: VCSquare (Lem 4.1)"]:::paper
        PV["productSelectionVC"]:::proved
        Q43["Sec 4.3: vc_quadratic_of_square"]:::proved
        T2["Theorem 2: vc_exp_of_square"]:::proved
        C42["Cor 4.2: vc_subdisks_of_squares"]:::proved

        VS -.-> Q43
        VS -.-> PV
        PV --> T2
        IT --> T2
        T2 --> C42
    end

    subgraph AA["Appendix A (C^1 Stokes and Mixed Derivatives)"]
        SC["eq:C1-stokes: rectangle_stokes_of_contDiffOn_one"]:::proved
        SP["1-form pullback: rectangle_pullback_stokes"]:::proved
        RL["Paper input: rectangle law (from Lelieuvre)"]:::paper
        TR["App A.2: thin_rectangle_mixed_derivatives"]:::proved

        SC --> SP
        RL -.-> TR
    end
```

---

## Headline Results

Theorem numbers follow the arXiv PDF ([2612.40212](https://arxiv.org/abs/2612.40212)).

| Paper result | Statement (summary) | Status in Lean | Lean statement |
|---|---|---|---|
| **Theorem 1** (§1) | $M(Y) \ge C^{-1} e^{\alpha R}$ on a hyperbolic disk of radius $R$ | Conditional on `DiskSquares` | [`disk_estimate_of_squares_ea`](QHTSmooth/SquareEstimate/Disk.lean#L72) |
| **Proposition 2.1** (§2) | $\varepsilon \le C e^{-\alpha s}$ on a characteristic square $[0,s]^2$ | Proved unconditionally | [`square_estimate_ea`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L155) |
| **Proposition 2.2** (§2) | $\varepsilon \le C e^{-\alpha \sqrt{w_0 s_1 s_2}}$ under a one-sided law | Proved unconditionally | [`one_sided_estimate_ea`](QHTSmooth/SquareEstimate/OneSidedEA.lean#L28) |
| **Lemma 2.3** (§2.1) | Product set with common upper angle bound $3\pi/4$ | Proved unconditionally | [`productSelection_of_incr_ge`](QHTSmooth/SquareEstimate/Product.lean#L197) |
| **Lemma 2.4** (§2.2) | Endpoint-averaging shell estimate | Proved unconditionally | [`endpoint_averaging`](QHTSmooth/SquareEstimate/Endpoint.lean#L146) |
| **§4.3** (`eq:vc-quadratic`) | $M/\kappa \ge (\kappa r)^2 / (2\pi + 1)$ (variable curvature) | Conditional on `VCSquare` | [`vc_quadratic_of_square`](QHTSmooth/SquareEstimate/VCQuadratic.lean#L42) |
| **Theorem 2** (§4.4) | $M/\kappa \ge \frac{1}{2}\exp\!\bigl((\log 2)\,\kappa r / 2^{15}\bigr)$ (variable curvature) | Conditional on `VCSquare` | [`vc_exp_of_square`](QHTSmooth/SquareEstimate/VCExp.lean#L199) |
| **Corollary 4.2** (§4.4) | Lower bound on $M(Y)$ from a family of normal subdisks | Conditional on `VCSquare` + restriction bound | [`vc_subdisks_of_squares`](QHTSmooth/SquareEstimate/VCExp.lean#L210) |
| **Appendix A** (`eq:C1-stokes`) | $C^1$ rectangle Stokes identity & smooth 1-form pullback corollary | Proved unconditionally | [`rectangle_stokes_of_contDiffOn_one`](QHTSmooth/SquareEstimate/StokesC1Local.lean#L12), [`rectangle_pullback_stokes`](QHTSmooth/SquareEstimate/StokesPullback.lean#L28) |
| **Appendix A.2** (after `eq:cross`) | Rectangle identity + $C^1$ regularity $\implies$ continuous mixed derivatives | Proved unconditionally | [`thin_rectangle_mixed_derivatives`](QHTSmooth/SquareEstimate/ThinRectangle.lean#L102) |

---

## Reproduce

Install [elan](https://github.com/leanprover/elan). With Git, Python 3, and Bash available, run
from the repository root:

```sh
lake exe cache get
bash Scripts/check.sh
```

This builds the library against Lean `4.36.0` (Mathlib pinned in
[lake-manifest.json](lake-manifest.json)) and verifies all 50 named declarations in
[`Audit.lean`](QHTSmooth/SquareEstimate/Audit.lean) use only `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorryAx`.

---

## Documentation & Citation

- **[COVERAGE.md](COVERAGE.md)** — section-by-section map from the PDF to Lean, plain-English
  definitions of `DiskSquares` and `VCSquare`, what remains paper-only, and notes on the retained
  legacy compression route.
- **[PROVENANCE.md](PROVENANCE.md)** — release tag, commit pins, manuscript SHA-256 digests,
  GitHub Actions runs, and author faithfulness-review history.
- **[CITATION.cff](CITATION.cff)** — citation metadata (cite both
  [arXiv:2612.40212](https://arxiv.org/abs/2612.40212) and the version-specific Zenodo DOI
  `10.5281/zenodo.25576186`).
- **[LICENSE](LICENSE)** / **[NOTICE](NOTICE)** — Apache-2.0.

AI tools assisted development of the Lean code. Kernel acceptance checks the proofs; the author
separately reviewed the active manuscript-facing statements for faithfulness to the paper.
