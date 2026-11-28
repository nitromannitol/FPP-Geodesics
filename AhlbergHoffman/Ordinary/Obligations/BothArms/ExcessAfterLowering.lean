/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ExcessAfterLoweringAuxMain

/-!
# The excess of a line after lowering one of its edges (12.2a)

Source: Part I, Section 12 and (12.2a) (lowering one edge of a line keeps it minimizing: every segment padded past e saves d, the most a simple competitor can save; (12.2a): d'_q(y) = d_q(y) + min{d, A_+(y), A_-(y)}).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The excess of a line after lowering one of its edges (12.2a)** (Part I, Section 12 and (12.2a)). Let `q` be a bigeodesic with
Busemann functions `Bp`, `Bm` of its forward and backward arms, and lower the weight of the `ie`-th edge
`e = {q ie, q (ie + 1)}` to `s ≤ ω e`. Then `q` is still a bigeodesic, and for every site `y` the finite excesses of `q`
through `y` in the lowered configuration tend to the old limit `(Bm + Bp)(y, q 0)` plus `min {d, A₊(y), A₋(y)}`, where
`d = ω e - s`, `A₊(y) = T(y, q ie) - Bp(y, q ie)` and `A₋(y) = T(y, q (ie + 1)) - Bm(y, q (ie + 1))`. -/
theorem tendsto_passExcess_update (ω : Config) (q : ℤ → ℤ × ℤ) (hq : IsBigeodesic ω q) (ie : ℕ) (s : ℝ≥0)
    (hs : s ≤ ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))))
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun j : ℕ => q j) Bp)
    (hBm : IsBusemann ω (fun j : ℕ => q (-(j : ℤ))) Bm) :
    IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) q ∧
      ∀ y : ℤ × ℤ, Tendsto (fun N : ℕ =>
        passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) y (q (-(N : ℤ))) (q N)) atTop
        (𝓝 (Bm y (q 0) + Bp y (q 0) + min ((ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) : ℝ) - s)
          (min ((passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)))
            ((passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) - Bm y (q ((ie : ℤ) + 1)))))) := by
  exact ExcessAfterLoweringAux.tendsto_lowered ω q hq ie s hs Bp Bm hBp hBm

end AhlbergHoffman.Ordinary
