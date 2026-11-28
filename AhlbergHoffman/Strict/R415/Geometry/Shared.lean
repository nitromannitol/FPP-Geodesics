/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Plane
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # One datum at each original cut, and the signed-cost telescope

This file treats costs at shared cuts, shared data and the tunnel charge. Only the
deterministic part is stated.

Incidence always refers to the original piece list, before removal. Datum selection
uses the fixed masks and never creates new irregular pieces. All formulas retain
signed endpoint arms; no measure appears.
-/

@[expose] public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.Geometry

/-- Prefer the preceding good original piece, then the following one;
otherwise use the prescribed reference datum. -/
def sharedDatum {α : Type*} (G : Finset ℕ) (request : ℕ → ℕ → α)
    (reference : ℕ → α) (h : ℕ) : α :=
  if 0 < h ∧ h-1 ∈ G then request (h-1) h
  else if h ∈ G then request h h else reference h

theorem sharedDatum_start {α : Type*} (G : Finset ℕ) (request : ℕ → ℕ → α)
    (reference : ℕ → α)
    (hcompatible : ∀ i, i ∈ G → i+1 ∈ G → request i (i+1) = request (i+1) (i+1))
    {i : ℕ} (hi : i ∈ G) : sharedDatum G request reference i = request i i := by
  unfold sharedDatum
  split_ifs with h
  · have he : i-1+1 = i := Nat.sub_add_cancel (by omega)
    simpa only [he] using hcompatible (i-1) h.2 (he ▸ hi)
  · exact rfl

theorem sharedDatum_end {α : Type*} (G : Finset ℕ) (request : ℕ → ℕ → α)
    (reference : ℕ → α) {i : ℕ} (hi : i ∈ G) :
    sharedDatum G request reference (i+1) = request i (i+1) := by
  simp only [sharedDatum,Nat.add_sub_cancel,Nat.zero_lt_succ,true_and,hi,ite_true]

/-- All three possible prescriptions belong to the original cut menu.
No extra irregular or omission charge is incurred by this choice. -/
theorem sharedDatum_mem {α : Type*} (G : Finset ℕ) (request : ℕ → ℕ → α)
    (reference : ℕ → α) (allowed : ℕ → Set α)
    (hleft : ∀ h, 0 < h → h-1 ∈ G → request (h-1) h ∈ allowed h)
    (hright : ∀ h, h ∈ G → request h h ∈ allowed h)
    (href : ∀ h, reference h ∈ allowed h) (h : ℕ) :
    sharedDatum G request reference h ∈ allowed h := by
  unfold sharedDatum
  split_ifs with hl hr
  · exact hleft h hl.1 hl.2
  · exact hright h hr
  · exact href h

theorem piece_cost_telescope (Q g : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, (Q i-g (i+1)+g i)) = (∑ i ∈ range m, Q i)-g m+g 0 := by
  induction m with
  | zero => simp only [sum_range_zero]; ring
  | succ m ih => rw [sum_range_succ,sum_range_succ,ih]; ring

end AhlbergHoffman.Strict.R415.Geometry
