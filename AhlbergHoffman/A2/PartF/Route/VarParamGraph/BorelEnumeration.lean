/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartB.IdealAux.SectorOrder

/-!
# Uniqueness of cylinder extrema

Antisymmetry on ends followed by uniqueness of geodesic
rays from a common root on the metric event. No chart-separation input is needed.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

theorem Route.F755 : Stmt.F755 := by
  intro P _ hP μ _ Q _ C _ J _ O _
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  intro x S γ γ' hγ hγ'
  constructor
  · intro hmin hmin'
    exact PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hγ hγ' |>.1
      (PartD.coalesce_of_endsLE_of_endsLE (hmin.2 γ' hmin'.1) (hmin'.2 γ hmin.1))
  · intro hmax hmax'
    exact PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hγ hγ' |>.1
      (PartD.coalesce_of_endsLE_of_endsLE (hmax'.2 γ hmax.1) (hmax.2 γ' hmax'.1))

end AhlbergHoffman.A2.PartF
