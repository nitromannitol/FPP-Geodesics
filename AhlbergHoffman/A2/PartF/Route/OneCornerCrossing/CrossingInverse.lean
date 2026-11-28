/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Inverse crossing shifts

Contour predecessor and successor are inverse, and
cocycle covariance cancels the recentering of the environment and level.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem ae_level_covariance (hF101 : Stmt.F101) (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {C : Canon} (hC : IsCanon P C) {r₁ r₂ : Slope}
    (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P) :
    ∀ᵐ ω ∂P, level C r₁ r₂ ω 0 = 0 ∧ ∀ z x : Vertex,
      level C r₁ r₂ (latticeShift z ω) x =
        level C r₁ r₂ ω (x + z) - level C r₁ r₂ ω z := by
  filter_upwards [hF101 P hP hC hr₁, hF101 P hP hC hr₂] with ω h₁ h₂
  have hz₁ := h₁.1 0 0 0
  have hz₂ := h₂.1 0 0 0
  refine ⟨by dsimp [level]; linarith only [hz₁, hz₂], ?_⟩
  intro z x
  have ha₁ := h₁.1 0 z (x + z)
  have ha₂ := h₂.1 0 z (x + z)
  simp only [level, h₁.2.2.2, h₂.2.2.2, zero_add]
  linarith only [ha₁, ha₂]

theorem crossBack_crossStep_of_covariance {A : Config → Vertex → ℝ} {ξ : State}
    (hq : ξ.q = 0) (hc : IsCrossing A ξ) (hzero : A ξ.ω 0 = 0)
    (hcov : ∀ z x : Vertex, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    crossBack A (crossStep A ξ) = ξ := by
  have hreg : ∀ x, A ξ.ω x ≠ ξ.s := fun x hx => hc.1 ⟨x, hx⟩
  let d := predData (A ξ.ω) ξ.s (ξ.q, ξ.i)
  have hi : succData (A ξ.ω) ξ.s d = (ξ.q, ξ.i) := succData_predData hreg hc.2
  have htrans := succData_cov (f := A ξ.ω) (f' := A (latticeShift d.1 ξ.ω))
    (s := ξ.s) (s' := ξ.s - A ξ.ω d.1) (φ := fun t => t - A ξ.ω d.1)
    (fun a b hab => sub_lt_sub_right hab _) d.1 (hcov d.1) rfl 0 d.2
  simp only [zero_add, hi, hq, zero_sub] at htrans
  change moveBack A ⟨latticeShift d.1 ξ.ω, ξ.s - A ξ.ω d.1,
    (succData (A (latticeShift d.1 ξ.ω)) (ξ.s - A ξ.ω d.1) (0, d.2)).1,
    (succData (A (latticeShift d.1 ξ.ω)) (ξ.s - A ξ.ω d.1) (0, d.2)).2⟩ = ξ
  rw [htrans]
  cases ξ with
  | mk ω s q i =>
    dsimp [moveBack] at *
    simp only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero,
      hcov, neg_add_cancel, hzero, zero_sub, sub_neg_eq_add, sub_add_cancel, hq]

theorem crossStep_crossBack_of_covariance {A : Config → Vertex → ℝ} {ξ : State}
    (hq : ξ.q = 0) (hc : IsCrossing A ξ) (hzero : A ξ.ω 0 = 0)
    (hcov : ∀ z x : Vertex, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    crossStep A (crossBack A ξ) = ξ := by
  have hreg : ∀ x, A ξ.ω x ≠ ξ.s := fun x hx => hc.1 ⟨x, hx⟩
  let d := succData (A ξ.ω) ξ.s (ξ.q, ξ.i)
  have hi : predData (A ξ.ω) ξ.s d = (ξ.q, ξ.i) := predData_succData hreg hc.2
  have htrans := predData_cov (f := A ξ.ω) (f' := A (latticeShift d.1 ξ.ω))
    (s := ξ.s) (s' := ξ.s - A ξ.ω d.1) (φ := fun t => t - A ξ.ω d.1)
    (fun a b hab => sub_lt_sub_right hab _) d.1 (hcov d.1) rfl 0 d.2
  simp only [zero_add, hi, hq, zero_sub] at htrans
  change moveBack A ⟨latticeShift d.1 ξ.ω, ξ.s - A ξ.ω d.1,
    (predData (A (latticeShift d.1 ξ.ω)) (ξ.s - A ξ.ω d.1) (0, d.2)).1,
    (predData (A (latticeShift d.1 ξ.ω)) (ξ.s - A ξ.ω d.1) (0, d.2)).2⟩ = ξ
  rw [htrans]
  cases ξ with
  | mk ω s q i =>
    dsimp [moveBack] at *
    simp only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero,
      hcov, neg_add_cancel, hzero, zero_sub, sub_neg_eq_add, sub_add_cancel, hq]

end OneCornerCrossingAux

theorem Route.F106 (hF101 : Stmt.F101) : Stmt.F106 := by
  intro P inst hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [OneCornerCrossingAux.ae_mem_crossSet
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁ hr₂),
    OneCornerCrossingAux.ae_crossMeasure_environment
      (OneCornerCrossingAux.ae_level_covariance hF101 P hP hC hr₁ hr₂)] with ξ hc hcov
  exact ⟨OneCornerCrossingAux.crossBack_crossStep_of_covariance hc.1 hc.2 hcov.1 hcov.2,
    OneCornerCrossingAux.crossStep_crossBack_of_covariance hc.1 hc.2 hcov.1 hcov.2⟩

end AhlbergHoffman.A2.PartF
