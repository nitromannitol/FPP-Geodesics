/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Collection
import Mathlib.Tactic

/-! # Quadratically many lattice sites in a square of linear radius -/

@[expose] public noncomputable section

open Module

namespace AhlbergHoffman.Strict.R415.P4

theorem lattice_basis_two (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Nonempty (Basis (Fin 2) ℤ Λ) := by
  have hrank : finrank ℤ Λ = 2 := by
    rw [ZLattice.rank ℝ Λ]
    simp only [Plane, finrank_pi, Fintype.card_fin]
  exact ⟨(Module.finBasis ℤ Λ).reindex (finCongr hrank)⟩

variable {Λ : Submodule ℤ Plane}

def latticeSquareGrid (b : Basis (Fin 2) ℤ Λ) (M : ℕ) (u : Fin M × Fin M) : Λ :=
  (u.1.val : ℤ) • b 0 + (u.2.val : ℤ) • b 1

theorem latticeSquareGrid_injective (b : Basis (Fin 2) ℤ Λ) (M : ℕ) :
    Function.Injective (latticeSquareGrid b M) := by
  intro u v huv
  have h0 := congrArg (fun x : Λ => b.repr x 0) huv
  have h1 := congrArg (fun x : Λ => b.repr x 1) huv
  simp [latticeSquareGrid] at h0 h1
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast h0
  · apply Fin.ext
    exact_mod_cast h1

theorem latticeSquareGrid_norm_le (b : Basis (Fin 2) ℤ Λ) (M : ℕ) (u : Fin M × Fin M) :
    ‖(latticeSquareGrid b M u : Plane)‖ ≤
      (M : ℝ) * (‖(b 0 : Plane)‖ + ‖(b 1 : Plane)‖) := by
  have hu0 : (u.1.val : ℝ) ≤ M := by exact_mod_cast u.1.isLt.le
  have hu1 : (u.2.val : ℝ) ≤ M := by exact_mod_cast u.2.isLt.le
  have h : ‖u.1.val • (b 0 : Plane) + u.2.val • (b 1 : Plane)‖ ≤
      (M : ℝ) * (‖(b 0 : Plane)‖ + ‖(b 1 : Plane)‖) := by
    calc ‖u.1.val • (b 0 : Plane) + u.2.val • (b 1 : Plane)‖
        ≤ ‖u.1.val • (b 0 : Plane)‖ + ‖u.2.val • (b 1 : Plane)‖ := norm_add_le _ _
      _ ≤ (u.1.val : ℝ) * ‖(b 0 : Plane)‖ + (u.2.val : ℝ) * ‖(b 1 : Plane)‖ :=
        add_le_add norm_nsmul_le norm_nsmul_le
      _ ≤ (M : ℝ) * ‖(b 0 : Plane)‖ + (M : ℝ) * ‖(b 1 : Plane)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hu0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _))
      _ = _ := by ring
  simpa only [latticeSquareGrid, Submodule.coe_add, Submodule.coe_smul_of_tower,
    natCast_zsmul] using h

end AhlbergHoffman.Strict.R415.P4
