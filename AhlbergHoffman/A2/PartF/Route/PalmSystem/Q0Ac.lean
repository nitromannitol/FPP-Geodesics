/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The inverse of the Palm site shift

Shifting to site minus one
is the two-sided inverse, by covariance of the enumerations.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F510 (hF508 : Stmt.F508) (hF509 : Stmt.F509) : Stmt.F510 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ X hX
  refine ⟨fun z => (latticeShift (X z.1 z.2 (-1)) z.1, z.2), ?_⟩
  filter_upwards [hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX,
    hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX] with ω henum hcov
  intro ρ hρ
  have hz := (henum ρ hρ).1
  have hp := (hcov ρ hρ 1).2 (-1)
  have hm := (hcov ρ hρ (-1)).2 1
  simp only [add_neg_cancel, neg_add_cancel, hz, zero_sub] at hp hm
  constructor
  · simp only [siteShift, hp, latticeShift_latticeShift, add_neg_cancel,
      latticeShift_zero]
  · simp only [siteShift, hm, latticeShift_latticeShift, add_neg_cancel,
      latticeShift_zero]

end AhlbergHoffman.A2.PartF
