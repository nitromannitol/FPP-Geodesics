/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal

/-!
# Rotation reduction for the interior Palm event

The reduction follows by selecting the Palm bigeodesic and
applying the rotation of the complete Palm data.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F543 (hF518 : Stmt.F518) (hF523 : Stmt.F523) : Stmt.F543 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ hpos
  obtain ⟨q₀, hq₀⟩ := hF518 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR
  obtain ⟨C', O', X', R', Q₀', q₀', hC', hO', hA', hX', hR', hQ₀', hrest⟩ :=
    hF523 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀
  exact ⟨C', O', X', R', Q₀', hC', hO', hA', hX', hR', hQ₀', hrest.2.1 ▸ hpos⟩

end AhlbergHoffman.A2.PartF
