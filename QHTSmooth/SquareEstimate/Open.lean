/-
# The unconditional theorems

Formerly the to-do list: step statements of `Steps.lean` not yet proved were
asserted here with `sorry`. Since session 5 all four are proved (`rescale` in
`Rescale.lean`, `productSelection` in `Product.lean`, `testIntegral` in
`TestFn.lean`, `compression` in `Compression.lean`), and this file contains no
`sorry`. The main theorems are restated without hypotheses. The proof is the compression route of
the paper at c177b85, kept as an alternate to the current one (endpoint averaging); the statements
do not depend on the route.
-/
import QHTSmooth.SquareEstimate.Main
import QHTSmooth.SquareEstimate.Rescale
import QHTSmooth.SquareEstimate.Product
import QHTSmooth.SquareEstimate.TestFn
import QHTSmooth.SquareEstimate.Compression

open Real

namespace QHTSmooth

/-- `(eq:compressed-sine)` (c177b85): proved in `Compression.lean` (session 5). -/
theorem compression : CompressionStmt := compression_proof

/-- **Proposition `thm:one-sided`**, unconditional: `one_sided_estimate_of_steps` with the
four step statements discharged. -/
theorem one_sided_estimate {s₁ s₂ w₀ ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hw : 0 < w₀) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s₁ 0 s₂)) (hA : AngleIn ω s₁ s₂ ε)
    (hlaw : OneSidedLaw ω s₁ s₂ w₀) :
    ε ≤ CConst * exp (-(alphaConst * sqrt (w₀ * s₁ * s₂))) :=
  one_sided_estimate_of_steps productSelection compression rescale testIntegral
    hs₁ hs₂ hw hε hε' hcont hA hlaw

/-- **Proposition `thm:square`**, unconditional. -/
theorem square_estimate {s ε : ℝ} {ω : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε' : ε ≤ π / 2)
    (hcont : ContinuousOn ω (rect 0 s 0 s)) (hA : AngleIn ω s s ε)
    (hH : RectIdentity ω s s) :
    ε ≤ CConst * exp (-alphaConst * s) :=
  square_estimate_of_steps productSelection compression rescale testIntegral
    hs hε hε' hcont hA hH

end QHTSmooth
