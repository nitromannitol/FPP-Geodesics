/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarInverse
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarLoops
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarMaps
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance

/-!
# Preservation of the marked crossing measure and distinct crossing edges

The good-time translation law,
intersected over the countable set of lattice shifts, applies to both adjacent cells.
The imported modules prove the inverse maps, the preservation of the marked
current, and the distinctness of crossed edges.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F803 (hF725 : Stmt.F725) : Stmt.F803 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD
  have hall := ae_all_iff.mpr (fun z : Vertex =>
    hF725 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  filter_upwards [hall] with ω hω
  intro ξ hξω hξ
  have hmem : ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω := hξω ▸ hξ.2.1
  have ht : ξ.t ∈ D.goodTimes ω ξ.ρ := hξω ▸ hξ.2.2
  exact ⟨hω _ ξ.ρ hmem ξ.t ht, hω _ ξ.ρ hmem ξ.t ht⟩

end AhlbergHoffman.A2.PartF
