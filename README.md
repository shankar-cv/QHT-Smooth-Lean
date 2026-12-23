# QHT-Smooth: Lean formalization of the analytical estimates

Companion software to Shankar C. Venkataramani,
*Exponential growth of peak curvature for C² isometric immersions of hyperbolic disks*.

The Lean 4 formalization checks the analytical estimates on characteristic
rectangles and the deductions of the disk estimates from explicitly stated
square-data hypotheses. It also checks C¹ pullback Stokes on closed coordinate
rectangles and the low-regularity mixed-derivative deduction in Appendix A.2.
The paper proves the geometric inputs; these are not asserted as axioms and
are not formalized here.

## Reproduce

Install the Lean toolchain manager [elan](https://github.com/leanprover/elan).
From the root of the source package, with Git, Python 3 and Bash available:

```sh
lake exe cache get
bash Scripts/check.sh
```

The pinned toolchain is Lean 4.36.0; lake-manifest.json pins Mathlib and its
transitive dependencies. The audit builds the library, evaluates every named
declaration in Audit.lean (50 named declarations) and fails on missing
results or nonstandard axioms (including sorryAx). The theorem statements can
be inspected directly in the Lean files listed in COVERAGE.md.

## Which proof?

The current manuscript uses endpoint averaging: see OneSidedEA.lean,
Endpoint.lean, Iteration.lean, Product.lean, Disk.lean, VCExp.lean,
VCQuadratic.lean and ThinRectangle.lean under QHTSmooth/SquareEstimate.
StokesC1Local.lean proves the scalar C¹ rectangle identity, and
StokesPullback.lean gives the finite-sum smooth-one-form corollary. The
functions and pullback map need C¹ regularity only on an open neighborhood
of the whole closed rectangle. Boundary orientation is counterclockwise.
For Hazzidakis, the model form dσ/τ is smooth on τ > 0; apply the scalar
local theorem there or smoothly localize near the compact chart image.
The earlier compression/test-function route remains in the source tree for
reproducibility and comparison; its older constants and auxiliary statements
are not the current manuscript certificate.

## Scope and citation

See [COVERAGE.md](COVERAGE.md) for exact statement correspondence, constants
and limits of the formalization. The source statements on the current path
were reviewed for faithfulness by the paper's author, including both Stokes
statements at development commit 7f89cc1 on December 23, 2026. AI tools assisted the
development and checking of Lean code; kernel acceptance and author
faithfulness review are distinct steps. The author is responsible for
the statements and the manuscript.

The code is distributed under Apache-2.0 (see LICENSE and NOTICE).
This software accompanies the manuscript as version 1.0.0. For citation,
use the version-specific archival DOI associated with the software release
and the corresponding paper reference. See [CITATION.cff](CITATION.cff) for
software metadata and [AUDIT-RECEIPT.txt](AUDIT-RECEIPT.txt) for verification
and provenance of the approved Lean source. The approved Stokes source
snapshot `e85fa97ac69d` passed the full standalone build and all 50 named
axiom audits on [GitHub Actions](https://github.com/shankar-cv/QHT-Smooth-Lean/actions/runs/51385448033).
