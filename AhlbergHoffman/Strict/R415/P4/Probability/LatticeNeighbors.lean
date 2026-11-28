/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeColors
import Mathlib.Tactic

/-! # Translation invariant finite collision neighborhoods -/

@[expose] public noncomputable section

open Set Finset

namespace AhlbergHoffman.Strict.R415.P4

variable (Λ : Submodule ℤ Plane) [DiscreteTopology Λ]

/-- All nonzero displacements of size at most `R`. -/
def latticeNeighborOffsets (R : ℝ) : Finset Λ :=
  ((lattice_finite_norm_le Λ R).toFinset).erase 0

/-- Distinct sites at distance at most `R` from the given center. -/
def latticeNeighbors (R : ℝ) (z : Λ) : Finset Λ :=
  (latticeNeighborOffsets Λ R).image (fun v => z+v)

theorem mem_latticeNeighbors (R : ℝ) (z w : Λ) :
    w ∈ latticeNeighbors Λ R z ↔ w ≠ z ∧ ‖(w : Plane)-z‖ ≤ R := by
  classical
  constructor
  · rintro hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hv0,hv⟩ := Finset.mem_erase.1 hv
    have hn := (Set.Finite.mem_toFinset (lattice_finite_norm_le Λ R)).1 hv
    change ‖(v : Plane)‖ ≤ R at hn
    refine ⟨fun h => hv0 (by simpa only [add_eq_left] using h), ?_⟩
    simpa only [Submodule.coe_add, add_sub_cancel_left] using hn
  · rintro ⟨hw,hn⟩
    apply Finset.mem_image.2
    refine ⟨w-z,Finset.mem_erase.2 ⟨by simpa only [sub_ne_zero] using hw,?_⟩,by abel⟩
    exact (Set.Finite.mem_toFinset (lattice_finite_norm_le Λ R)).2 hn

theorem latticeNeighbors_no_self (R : ℝ) (z : Λ) : z ∉ latticeNeighbors Λ R z := by
  intro hz
  exact ((mem_latticeNeighbors Λ R z z).1 hz).1 rfl

theorem latticeNeighbors_symm (R : ℝ) (z w : Λ) (h : w ∈ latticeNeighbors Λ R z) :
    z ∈ latticeNeighbors Λ R w := by
  obtain ⟨hne,hn⟩ := (mem_latticeNeighbors Λ R z w).1 h
  exact (mem_latticeNeighbors Λ R w z).2 ⟨hne.symm, by simpa only [norm_sub_rev] using hn⟩

theorem latticeNeighbors_card_le (R : ℝ) (z : Λ) :
    (latticeNeighbors Λ R z).card ≤ (latticeNeighborOffsets Λ R).card :=
  Finset.card_image_le

end AhlbergHoffman.Strict.R415.P4
