/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeGrid
public import AhlbergHoffman.Strict.R415.P4.Probability.SiteLists
import Mathlib.Tactic

/-! # Comparing lattice-coordinate visit length with geometric visit length -/

@[expose] public noncomputable section

open Module Finset

namespace AhlbergHoffman.Strict.R415.P4

variable {Λ : Submodule ℤ Plane}

def latticeVisitLength (start : Λ) : List Λ → ℝ
  | [] => 0
  | z :: l => ‖(z : Plane) - start‖ + latticeVisitLength z l

theorem latticeVisitLength_nonneg (start : Λ) (l : List Λ) : 0 ≤ latticeVisitLength start l := by
  induction l generalizing start with
  | nil => exact le_rfl
  | cons z l ih => exact add_nonneg (norm_nonneg _) (ih z)

theorem lattice_coordinate_norm_bound [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Basis (Fin 2) ℤ Λ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : Λ, (gridNorm (b.equivFun z) : ℝ) ≤ B * ‖(z : Plane)‖ := by
  let f : Plane ≃L[ℝ] Plane := (b.ofZLatticeBasis ℝ).equivFun.toContinuousLinearEquiv
  let B : ℝ := 2 * ‖f.toContinuousLinearMap‖ + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith only [norm_nonneg f.toContinuousLinearMap]
  refine ⟨B, hB, fun z => ?_⟩
  have hcoeff (i : Fin 2) : ((b.equivFun z i : ℤ) : ℝ) = f (z : Plane) i := by
    simp only [f, LinearEquiv.coe_toContinuousLinearEquiv', Basis.equivFun_apply,
      Basis.ofZLatticeBasis_repr_apply]
  have hcoord i : |((b.equivFun z i : ℤ) : ℝ)| ≤ ‖f (z : Plane)‖ := by
    rw [hcoeff]
    exact (norm_le_pi_norm (f (z : Plane)) i)
  calc (gridNorm (b.equivFun z) : ℝ) = ∑ i, |((b.equivFun z i : ℤ) : ℝ)| := by
        simp only [gridNorm, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ ∑ _ : Fin 2, ‖f (z : Plane)‖ := sum_le_sum (fun i _ => hcoord i)
    _ = 2 * ‖f (z : Plane)‖ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 2 * (‖f.toContinuousLinearMap‖ * ‖(z : Plane)‖) :=
      mul_le_mul_of_nonneg_left (f.toContinuousLinearMap.le_opNorm _) (by norm_num)
    _ ≤ B * ‖(z : Plane)‖ := by
      dsimp [B]
      nlinarith only [norm_nonneg (z : Plane)]

theorem lattice_coordinate_visit_bound (b : Basis (Fin 2) ℤ Λ) {B : ℝ}
    (hB : ∀ z : Λ, (gridNorm (b.equivFun z) : ℝ) ≤ B * ‖(z : Plane)‖)
    (start : Λ) (l : List Λ) :
    (siteVisitLength (b.equivFun start) (l.map b.equivFun) : ℝ) ≤ B * latticeVisitLength start l := by
  induction l generalizing start with
  | nil => simp only [List.map_nil, siteVisitLength_nil, latticeVisitLength, Nat.cast_zero, mul_zero, le_refl]
  | cons z l ih =>
    rw [List.map_cons, siteVisitLength_cons, Nat.cast_add]
    have hhead := hB (z - start)
    rw [map_sub, Submodule.coe_sub] at hhead
    calc (gridNorm (b.equivFun z - b.equivFun start) : ℝ) +
          (siteVisitLength (b.equivFun z) (l.map b.equivFun) : ℝ)
        ≤ B * ‖(z : Plane) - start‖ + B * latticeVisitLength z l := add_le_add hhead (ih z)
      _ = _ := by rw [latticeVisitLength, mul_add]

end AhlbergHoffman.Strict.R415.P4
