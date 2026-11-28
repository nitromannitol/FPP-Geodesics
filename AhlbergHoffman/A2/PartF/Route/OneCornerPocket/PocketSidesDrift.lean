/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.PartA.Obligations.References

/-!
# Telescoping the drift

Covariance identifies each backward drift increment;
additivity telescopes their finite sum.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F117 (hF101 : Stmt.F101) (hF108 : Stmt.F108) : Stmt.F117 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha _ hr₁ hr₂ _
  have haD := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hu.1.1 ha
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  apply hac.ae_le
  filter_upwards [hF108 P hP hC hr₁.1 hr₂.1,
    OneCornerCrossingAux.ae_crossMeasure_environment (hF101 P hP hC hr₂.1),
    OneCornerCrossingAux.ae_crossMeasure_environment (hF101 P hP hC haD)] with ξ horb h₂ hₐ
  have hinc (j : ℕ) : drift C r₁ r₂ a ((crossBack (level C r₁ r₂))^[j] ξ) =
      C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ (-(j : ℤ)))
        (xMinus (level C r₁ r₂) ξ (-(j : ℤ) - 1)) -
      C.B a ξ.ω (xMinus (level C r₁ r₂) ξ (-(j : ℤ)))
        (xMinus (level C r₁ r₂) ξ (-(j : ℤ) - 1)) := by
    obtain ⟨he, hx⟩ := horb.2 j
    rw [drift, he, (hx 0).2.1, (hx (-1)).2.1, h₂.2.2.2, hₐ.2.2.2]
    simp only [sub_add_cancel, zero_sub]
    rw [show (-1 : ℤ) - (j : ℤ) = -(j : ℤ) - 1 by omega]
  intro N
  have hs₂ (x : Vertex) : C.B r₂ ξ.ω x x = 0 := by
    have := h₂.1 x x x
    linarith
  have hsₐ (x : Vertex) : C.B a ξ.ω x x = 0 := by
    have := hₐ.1 x x x
    linarith
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero,
      neg_zero, hs₂, hsₐ, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hinc N,
      h₂.1 (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ)))
        (xMinus (level C r₁ r₂) ξ (-((N + 1 : ℕ) : ℤ))),
      hₐ.1 (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ)))
        (xMinus (level C r₁ r₂) ξ (-((N + 1 : ℕ) : ℤ)))]
    have he : -((N + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 := by omega
    rw [he]
    ring

end AhlbergHoffman.A2.PartF
