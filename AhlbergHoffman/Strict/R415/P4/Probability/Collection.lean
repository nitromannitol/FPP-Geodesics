/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeMatching
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # The finite-volume directed collection maximum

Empty and singleton chains are
included. The collection assumption is a bound on this maximum.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

abbrev Plane := Fin 2 → ℝ

variable (Λ : Submodule ℤ Plane) [DiscreteTopology Λ]

theorem finite_square_vertices (L : ℝ) (x : Plane) :
    {z : Λ | ‖(z : Plane) - x‖ ≤ L}.Finite := by
  apply (lattice_finite_norm_le Λ (L + ‖x‖)).subset
  intro z hz
  calc ‖(z : Plane)‖ = ‖((z : Plane) - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖(z : Plane) - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ L + ‖x‖ := add_le_add hz le_rfl

def squareVertices (L : ℝ) (x : Plane) : Finset Λ := (finite_square_vertices Λ L x).toFinset

theorem mem_squareVertices (L : ℝ) (x : Plane) (z : Λ) :
    z ∈ squareVertices Λ L x ↔ ‖(z : Plane) - x‖ ≤ L := Set.Finite.mem_toFinset _

theorem mem_squareVertices_iff (L : ℝ) (x : Plane) (z : Λ) :
    z ∈ squareVertices Λ L x ↔ ∀ i, |(z : Plane) i - x i| ≤ L := by
  rw [mem_squareVertices, pi_norm_le_iff_of_nonempty]
  rfl

/-- A finite site set is admitted precisely when it can be listed as a
directed chain with the specified coordinate gaps. -/
def IsCollectionChain (K : Set Plane) (r₀ : ℝ) (S : Finset Λ) : Prop :=
  ∃ l : List Λ, l.Nodup ∧ l.toFinset = S ∧
    l.IsChain (fun (z w : Λ) => (w : Plane) - z ∈ K ∧ ∀ i, r₀ ≤ (w : Plane) i - (z : Plane) i)

def collectionFamily (K : Set Plane) (r₀ L : ℝ) (x : Plane) : Finset (Finset Λ) :=
  by
    classical
    exact (squareVertices Λ L x).powerset.filter (IsCollectionChain Λ K r₀)

theorem mem_collectionFamily (K : Set Plane) (r₀ L : ℝ) (x : Plane) (S : Finset Λ) :
    S ∈ collectionFamily Λ K r₀ L x ↔
      S ⊆ squareVertices Λ L x ∧ IsCollectionChain Λ K r₀ S := by
  simp only [collectionFamily, mem_filter, Finset.mem_powerset]

variable {Ω : Type*} [MeasurableSpace Ω]

def collectionMaximum (Y : Λ → Ω → ℝ≥0) (K : Set Plane) (r₀ L : ℝ) (x : Plane) (ω : Ω) : ℝ≥0 :=
  (collectionFamily Λ K r₀ L x).sup (fun S => ∑ z ∈ S, Y z ω)

theorem measurable_collectionMaximum (Y : Λ → Ω → ℝ≥0) (hY : ∀ z, Measurable (Y z))
    (K : Set Plane) (r₀ L : ℝ) (x : Plane) :
    Measurable (collectionMaximum Λ Y K r₀ L x) := by
  classical
  have hm (A : Finset (Finset Λ)) : Measurable (fun ω => A.sup (fun S => ∑ z ∈ S, Y z ω)) := by
    induction A using Finset.induction_on with
    | empty => exact measurable_const
    | insert S A hS ih =>
      simp only [Finset.sup_insert]
      exact (Finset.measurable_sum _ (fun z _ => hY z)).sup ih
  exact hm _

omit [MeasurableSpace Ω] in
theorem sum_le_collectionMaximum (Y : Λ → Ω → ℝ≥0) (K : Set Plane) (r₀ L : ℝ)
    (x : Plane) (S : Finset Λ) (hS : S ⊆ squareVertices Λ L x)
    (hchain : IsCollectionChain Λ K r₀ S) (ω : Ω) :
    ∑ z ∈ S, Y z ω ≤ collectionMaximum Λ Y K r₀ L x ω :=
  Finset.le_sup (f := fun S => ∑ z ∈ S, Y z ω) ((mem_collectionFamily Λ K r₀ L x S).2 ⟨hS, hchain⟩)

omit [MeasurableSpace Ω] in
theorem singleton_le_collectionMaximum (Y : Λ → Ω → ℝ≥0) (K : Set Plane) (r₀ L : ℝ)
    (x : Plane) (z : Λ) (hz : ‖(z : Plane) - x‖ ≤ L) (ω : Ω) :
    Y z ω ≤ collectionMaximum Λ Y K r₀ L x ω := by
  have hs : {z} ⊆ squareVertices Λ L x := singleton_subset_iff.2 ((mem_squareVertices Λ L x z).2 hz)
  have hc : IsCollectionChain Λ K r₀ {z} := ⟨[z], by simp, by simp, by simp⟩
  simpa only [sum_singleton] using sum_le_collectionMaximum Λ Y K r₀ L x {z} hs hc ω

theorem empty_mem_collectionFamily (K : Set Plane) (r₀ L : ℝ) (x : Plane) :
    ∅ ∈ collectionFamily Λ K r₀ L x :=
  (mem_collectionFamily Λ K r₀ L x ∅).2 ⟨empty_subset _, [], by simp, by simp, by simp⟩

end AhlbergHoffman.Strict.R415.P4
