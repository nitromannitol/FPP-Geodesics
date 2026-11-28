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
public import AhlbergHoffman.Ordinary.Core.Completion
import AhlbergHoffman.Ordinary.Obligations.BothArms.IndependentCompletionsAuxLaw

/-!
# The two completions are independent copies of the law

Source: Part I, Section 11 (the two completed environments are independent because they use disjoint sets of the original coordinates and independent fillings; each has the original iid law).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The two completions are independent copies of the law** (Part I, Section 11). For i.i.d. weights of law `F`, if
`ω`, `ξ⁺`, `ξ⁻` are independent configurations of law `P`, then the pair `(ω⁺, ω⁻)` of the upper completion of `ω` by
`ξ⁺` and the lower completion of `ω` by `ξ⁻` has law `P ⊗ P`. -/
theorem map_completions_eq_prod (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) :
    (P.prod (P.prod P)).map
      (fun t : Config × Config × Config => (upperCompletion t.1 t.2.1, lowerCompletion t.1 t.2.2)) = P.prod P := by
  have hPi := IndependentCompletionsAux.eq_infinitePi_of_iid hPF
  rw [hPi]
  exact IndependentCompletionsAux.map_completions_infinitePi F

end AhlbergHoffman.Ordinary
