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
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MapUpdateProdEqAuxGeometry

/-!
# Resampling one coordinate preserves the law

Source: Part I, Section 9 and (9.1) (replace just that coordinate by one independent draw of its original law: each output has the original law).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Resampling one coordinate preserves the law** (Part I, Section 9 and (9.1)). If the weights are i.i.d. of law `F`, replacing
the weight of a fixed edge `e` by an independent draw of `F` gives again a configuration of law `P`. -/
theorem map_update_prod_eq (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (e : Edge) :
    (P.prod F).map (fun p : Config × ℝ≥0 => Function.update p.1 e p.2) = P := by
  classical
  have hPi := MapUpdateProdEqAux.eq_infinitePi_of_iIndepFun hPF.1 hPF.2
  rw [hPi]
  exact MapUpdateProdEqAux.map_update_prod_infinitePi F e

end AhlbergHoffman.Ordinary
