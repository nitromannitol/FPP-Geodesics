/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket

public import AhlbergHoffman.A2.PartD.Route.DefectX3.Defect
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Finite defect sublevels

Distinct slopes give different rays, and the defect diverges along them,
leaving only finitely many possible indices.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

theorem Route.F130 : Stmt.F130 := by
  intro P _ hP C hC a r ha hr har
  filter_upwards [PartD.ae_defect_tendsto_atTop_proof P hP (hC r hr).1,
    PartA.ae_not_coalesce_of_slopes_ne (hC a ha).1 (hC r hr).1 har,
    (hC a ha).1.1.2.1, (hC r hr).2] with ω hd hne hGa hBr
  obtain ⟨B, hB, hdiv⟩ := hd
  have heq := R418.isBusemann_unique hB (hBr 0)
  subst B
  intro x M₀
  have hdiff : C.G a ω x ≠ C.G r ω x := by
    intro he
    exact hne x x ⟨0, 0, fun k => by simpa only [zero_add] using congrFun he k⟩
  have ht := (hdiv x (C.G a ω x) (hGa x) hdiff).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop M₀))
  apply ((Set.finite_Iio N).image (C.G a ω x)).subset
  rintro w ⟨⟨j, rfl⟩, hj⟩
  refine ⟨j, ?_, rfl⟩
  by_contra h
  exact (not_lt_of_ge hj) (hN j (le_of_not_gt h))

end AhlbergHoffman.A2.PartF
