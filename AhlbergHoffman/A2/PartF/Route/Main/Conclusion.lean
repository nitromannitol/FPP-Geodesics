/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Main
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# Conclusion of the bigeodesic argument

This file assembles the Palm reductions and the final contradiction. Every input from the rest of the proof
is an explicit statement hypothesis.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- The positive-probability bigeodesic assumption reduces to the positive Palm case,
possibly after the change of data supplied by the rotation reduction. -/
theorem Route.F869 (hF200 : Stmt.F200) (hF201 : Stmt.F201) (hF202 : Stmt.F202)
    (hF209 : Stmt.F209) (hF217 : Stmt.F217) (hF501 : Stmt.F501) (hF507 : Stmt.F507)
    (hF510 : Stmt.F510) (hF505 : Stmt.F505) (hF529 : Stmt.F529) (hF543 : Stmt.F543)
    (hF868 : Stmt.F868) : Stmt.F869 := by
  intro P inst hP hpos
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨Q, hQ⟩ := hF201 P hP
  obtain ⟨C, hC⟩ := hF202 P hP
  obtain ⟨J, hJ⟩ := hF209 P hP hμ hQ (hF200 P hP hpos)
  obtain ⟨O, hO⟩ := hF217 P hP hμ hQ hC hJ
  obtain ⟨t₀, δ₀, γ, hc⟩ := (hasDownwardFiniteEnergy_iff P).1 hP.downwardFiniteEnergy
  obtain ⟨H₀, hH₀, hA⟩ := hF501 P hP hμ hQ hC hJ hc
  obtain ⟨X, hX⟩ := hF507 P hP hμ hQ hC hJ hc H₀ hH₀
  obtain ⟨R, hR⟩ := hF510 P hP hμ hQ hC hJ hc H₀ hH₀ hX
  obtain ⟨Q₀, hQ₀⟩ := hF505 P hP hμ hQ hC hJ hc H₀ hH₀
  rcases hF529 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ with hp | hm
  · exact hF868 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hp
  · obtain ⟨C', O', X', R', Q₀', hC', hO', hA', hX', hR', hQ₀', hp⟩ :=
      hF543 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hm
    exact hF868 P hP hμ hQ hC' hJ hO' hc H₀ hH₀ hA' hX' hR' hQ₀' hp

end AhlbergHoffman.A2.PartF
