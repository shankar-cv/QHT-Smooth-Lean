# Provenance and Verification Record

This file collects the commit pins, manuscript digests, toolchain versions, CI verification runs,
and author faithfulness-review history for `QHT-Smooth-Lean` (moved out of `README.md` and
`COVERAGE.md` to keep those guides concise for readers).

## Archival Release (`v1.0.0`, immutable)

- **Repository:** <https://github.com/shankar-cv/QHT-Smooth-Lean>
- **Release tag:** [`v1.0.0`](https://github.com/shankar-cv/QHT-Smooth-Lean/releases/tag/v1.0.0) at commit `3a8bfa77a80754c012d064498d94ce2157168c49`
- **Zenodo version-specific DOI:** <https://doi.org/10.5281/zenodo.25576186>
- **Zenodo concept DOI:** <https://doi.org/10.5281/zenodo.25576185>
- **Companion arXiv paper:** <https://arxiv.org/abs/2612.40212>
- **License:** Apache-2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE))

All Lean source files (31 `.lean` files), `lakefile.lean`, `lake-manifest.json`,
`lean-toolchain`, and `AUDIT-RECEIPT.txt` remain byte-for-byte identical to the `v1.0.0` release.
Documentation updates after `v1.0.0` (including tag `v1.0.1`) do not modify any Lean code.
`SHA256SUMS` was regenerated for `v1.0.1` to cover the updated documentation and this file.

## Verified Toolchain and Dependencies

- **Lean:** `4.36.0` (pinned in [lean-toolchain](lean-toolchain))
- **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in [lake-manifest.json](lake-manifest.json))
- **Package name:** `QHTSmoothLean` ([lakefile.lean](lakefile.lean))

## Continuous Integration Verification

- **Release commit `3a8bfa77a80754c012d064498d94ce2157168c49` (`v1.0.0`):**
  [GitHub Actions run 51389973998](https://github.com/shankar-cv/QHT-Smooth-Lean/actions/runs/51389973998) —
  18,310 Lean build jobs; all 50 named axiom audits in `Audit.lean` passed using only
  `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).
- **Approved Stokes source snapshot `e85fa97ac69dd2857c69459bd2afd52a52ea9a8d`:**
  [GitHub Actions run 51385448033](https://github.com/shankar-cv/QHT-Smooth-Lean/actions/runs/51385448033) —
  full standalone build and all 50 named axiom audits passed with standard axioms and no `sorryAx`.

Machine-readable verification details and checksums are in [AUDIT-RECEIPT.txt](AUDIT-RECEIPT.txt)
and [SHA256SUMS](SHA256SUMS).

## Development Source Pins and Author Faithfulness Review

- **Lean source snapshot (all 31 `.lean` files):** copied byte-for-byte from development commit
  `dd5622b5c4e786f0d96b12cbdff757bf5d9cd2d3`. Proof files are unchanged from approved Stokes
  commit `7f89cc11e27f016eb0513efc2a4ad272924e90cd`.
- **Author faithfulness review (Stokes):** both Stokes statements (`rectangle_stokes_of_contDiffOn_one`,
  `rectangle_pullback_stokes`) explicitly approved on December 23, 2026 at development commit
  `7f89cc11e27f016eb0513efc2a4ad272924e90cd` (recorded at
  `dd5622b5c4e786f0d96b12cbdff757bf5d9cd2d3`).
- **Author faithfulness review (square, disk, variable-curvature, and thin-rectangle estimates):**
  earlier review record `d3d7731279144f9b44372cb6303a0c14a847edad` (covering the active
  endpoint-averaging, disk, variable-curvature, and Appendix A.2 statements).
- **Author faithfulness review (retained compression route, `L-6`–`L-11`):**
  `oneSidedLaw_reflSupp`, `compression`, `chord_bound`, `weak_linear_of_weak_sine`, `rescale`,
  `testIntegral`, `test_endgame`, `test_bound_of_integral_ineq`, `constants_ok`, and
  `exponent_bound` reviewed and approved on December 25, 2026 against development commit `de987a8`
  (recorded at `aaeb06b`), completing human review of all QHT-Smooth ledger rows (`L-1`–`L-20`).
- **Manuscript source pins (read-only development repo):**
  - `QHT-Smooth` HEAD: `bff427f7f3d2fffe37e45624ba53a37809b79167`
  - Live manuscript blob reviewed for Stokes: `a1492dabdc22d24715007d289a0607ddcfac203b`
    (SHA-256 `b37fac79fddac7bedb76a3a417af85b5112efbb09905878fca368247a56664a6`)
  - Earlier reviewed mathematical-source SHA-256:
    `5d703253324cd128a0317cbab7a800e952de7bac57c2a1a82953e188f5088cce`

AI tools assisted development and checking of the Lean code. Kernel verification proves that the
stated Lean theorems follow from standard axioms; faithfulness of those statements to the
manuscript is a separate review performed by the author, who takes responsibility for the
statements and the manuscript.
