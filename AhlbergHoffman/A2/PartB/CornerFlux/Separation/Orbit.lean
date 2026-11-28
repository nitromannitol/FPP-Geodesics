/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2.Defs
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Jump

/-!
# The two-sided orbit of a crossing state

The successor is a bijection, so the orbit of a crossing state is indexed by `ℤ`.  Its cells
form a dual line `ℓ n = (orb ξ n).q` with unit steps, which crosses at each step the primal edge
`crossedEdge (orb ξ n)`, always from its higher to its lower end.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour

section

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The successor as a permutation of the crossing states. -/
noncomputable def succEquiv (L : Config → ℝ) (B : Config → ℝ → Cocycle) :
    Equiv.Perm (CrossingState L B) :=
  Equiv.ofBijective (crossingSuccessor L B) crossingSuccessor_bijective

/-- The two-sided orbit of a crossing state. -/
noncomputable def orb (ξ : CrossingState L B) (n : ℤ) : CrossingState L B :=
  ((succEquiv L B) ^ n) ξ

theorem orb_zero (ξ : CrossingState L B) : orb ξ 0 = ξ := by simp [orb]

theorem orb_succ (ξ : CrossingState L B) (n : ℤ) :
    orb ξ (n + 1) = crossingSuccessor L B (orb ξ n) := by
  unfold orb
  rw [add_comm, zpow_add, zpow_one]
  rfl

theorem orb_natCast (ξ : CrossingState L B) (k : ℕ) :
    orb ξ (k : ℤ) = (crossingSuccessor L B)^[k] ξ := by
  induction k with
  | zero => simp [orb_zero]
  | succ k ih =>
    rw [Nat.cast_succ, orb_succ, ih, Function.iterate_succ_apply']

theorem orb_pred (ξ : CrossingState L B) (n : ℤ) :
    orb ξ (n - 1) = crossingPredecessor L B (orb ξ n) := by
  have h := orb_succ ξ (n - 1)
  rw [sub_add_cancel] at h
  rw [h, crossingPredecessor_crossingSuccessor]

theorem orb_neg_natCast (ξ : CrossingState L B) (k : ℕ) :
    orb ξ (-(k : ℤ)) = (crossingPredecessor L B)^[k] ξ := by
  induction k with
  | zero => simp [orb_zero]
  | succ k ih =>
    rw [Nat.cast_succ, neg_add, ← sub_eq_add_neg, orb_pred, ih, Function.iterate_succ_apply']

theorem orb_env (ξ : CrossingState L B) (n : ℤ) :
    (orb ξ n).ω = ξ.ω ∧ (orb ξ n).t = ξ.t ∧ (orb ξ n).s = ξ.s := by
  induction n using Int.induction_on with
  | zero => rw [orb_zero]; exact ⟨rfl, rfl, rfl⟩
  | succ n ih => rw [orb_succ]; exact ih
  | pred n ih => rw [orb_pred]; exact ih

/-- The orbit's cells: the dual line. -/
noncomputable def orbCell (ξ : CrossingState L B) (n : ℤ) : Vertex := (orb ξ n).q

/-- The orbit's exit edges. -/
noncomputable def orbDir (ξ : CrossingState L B) (n : ℤ) : Fin 4 := (orb ξ n).i

theorem orbCell_succ (ξ : CrossingState L B) (n : ℤ) :
    orbCell ξ (n + 1) = orbCell ξ n + step (orbDir ξ n) := by
  unfold orbCell orbDir
  rw [orb_succ]
  rfl

theorem dualEdge_orb (ξ : CrossingState L B) (n : ℤ) :
    Separation.dualEdge (orbCell ξ) (orbDir ξ) n = crossedEdge (orb ξ n) := rfl

/-- No primal edge is crossed in both directions by the orbit: the profile decreases along the
crossing. -/
theorem orb_no_opposite (ξ : CrossingState L B) (n m : ℤ) :
    Separation.dualEdge (orbCell ξ) (orbDir ξ) n ≠
      (Separation.dualEdge (orbCell ξ) (orbDir ξ) m).swap := by
  intro h
  have hn := (orb ξ n).outgoing
  have hm := (orb ξ m).outgoing
  obtain ⟨hω, ht, hs⟩ := orb_env ξ n
  obtain ⟨hω', ht', hs'⟩ := orb_env ξ m
  unfold IsOutgoing at hn hm
  rw [hω, ht, hs] at hn
  rw [hω', ht', hs'] at hm
  simp only [Separation.dualEdge, Prod.swap_prod_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold orbCell orbDir at h1 h2
  rw [h1] at hn
  rw [h2] at hn
  linarith [hn.1, hn.2, hm.1, hm.2]

theorem not_orbitCrosses_orb {ξ : CrossingState L B} {e : Vertex × Vertex}
    (h : ¬ OrbitCrosses L B ξ e) (n : ℤ) :
    Separation.dualEdge (orbCell ξ) (orbDir ξ) n ≠ e ∧
      Separation.dualEdge (orbCell ξ) (orbDir ξ) n ≠ e.swap := by
  rw [dualEdge_orb]
  constructor
  · intro he
    apply h
    rcases le_or_gt 0 n with hn | hn
    · refine ⟨n.toNat, orb ξ n, Or.inl ?_, Or.inl he⟩
      rw [← orb_natCast, Int.toNat_of_nonneg hn]
    · refine ⟨(-n).toNat, orb ξ n, Or.inr ?_, Or.inl he⟩
      rw [← orb_neg_natCast, Int.toNat_of_nonneg (by omega), neg_neg]
  · intro he
    apply h
    rcases le_or_gt 0 n with hn | hn
    · refine ⟨n.toNat, orb ξ n, Or.inl ?_, Or.inr he⟩
      rw [← orb_natCast, Int.toNat_of_nonneg hn]
    · refine ⟨(-n).toNat, orb ξ n, Or.inr ?_, Or.inr he⟩
      rw [← orb_neg_natCast, Int.toNat_of_nonneg (by omega), neg_neg]

end

end AhlbergHoffman.A2.PartB.CornerFlux
