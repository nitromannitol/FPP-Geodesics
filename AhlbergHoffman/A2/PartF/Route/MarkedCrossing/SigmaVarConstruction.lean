/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# Domains of the marked side times

This follows from the endpoint and length
identifications and the time window carried by every marked state.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F806 (hF708 : Stmt.F708) : Stmt.F806 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb _ D hD
  filter_upwards [hF708 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω hω
  intro ξ hξ hρ
  subst ω
  exact (hω ξ.ρ hρ).2.2.2.2 ξ.t ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩

end AhlbergHoffman.A2.PartF
