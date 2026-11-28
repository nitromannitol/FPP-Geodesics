/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ConnectionAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.RunAlongLine

/-! # Concatenation of vertex sequences with cost and locality bounds -/

@[expose] public section

namespace AhlbergHoffman.Ordinary.ConnectionAux

open R413

def join (z q : ℕ → ℤ × ℤ) (l : ℕ) (k : ℕ) : ℤ × ℤ :=
  if k ≤ l then z k else q (k - l)

theorem join_left (z q : ℕ → ℤ × ℤ) {l k : ℕ} (hk : k ≤ l) : join z q l k = z k :=
  ite_eq_left hk

theorem join_right {z q : ℕ → ℤ × ℤ} {l : ℕ} (h : z l = q 0) (k : ℕ) :
    join z q l (l + k) = q k := by
  by_cases hk : k = 0
  · subst k; simpa only [Nat.add_zero, join_left _ _ le_rfl] using h
  · simp only [join, ite_eq_right (show ¬ l + k ≤ l by omega), Nat.add_sub_cancel_left]

theorem join_path {z q : ℕ → ℤ × ℤ} {l t : ℕ} (hz : IsLPath z l) (hq : IsLPath q t)
    (h : z l = q 0) : IsLPath (join z q l) (l + t) := by
  intro k hk
  by_cases hkl : k < l
  · rw [join_left _ _ hkl.le, join_left _ _ (by omega)]
    exact hz k hkl
  · have heq : k = l + (k - l) := by omega
    rw [heq, join_right h, show l + (k - l) + 1 = l + (k - l + 1) by omega, join_right h]
    exact hq (k - l) (by omega)

theorem join_cost (ω : Config) {z q : ℕ → ℤ × ℤ} {l t : ℕ} (h : z l = q 0) :
    segCost ω (join z q l) 0 (l + t) = segCost ω z 0 l + segCost ω q 0 t := by
  simp only [segCost, Finset.sum_Ico_eq_sum_range, Nat.sub_zero, Nat.zero_add, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [join_left _ _ hk'.le, join_left _ _ (by omega)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [join_right h, show l + k + 1 = l + (k + 1) by omega, join_right h]

theorem join_vertices {z q : ℕ → ℤ × ℤ} {l t : ℕ} {P : ℤ × ℤ → Prop}
    (hz : ∀ k ≤ l, P (z k)) (hq : ∀ k ≤ t, P (q k)) :
    ∀ k ≤ l + t, P (join z q l k) := by
  intro k hk
  by_cases hkl : k ≤ l
  · rw [join_left _ _ hkl]; exact hz _ hkl
  · simp only [join, ite_eq_right hkl]; exact hq _ (by omega)

theorem join_edges {z q : ℕ → ℤ × ℤ} {l t : ℕ} {Q : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    (h : z l = q 0) (hz : ∀ k < l, Q (z k) (z (k + 1)))
    (hq : ∀ k < t, Q (q k) (q (k + 1))) :
    ∀ k < l + t, Q (join z q l k) (join z q l (k + 1)) := by
  intro k hk
  by_cases hkl : k < l
  · rw [join_left _ _ hkl.le, join_left _ _ (by omega)]; exact hz k hkl
  · have heq : k = l + (k - l) := by omega
    rw [heq, join_right h, show l + (k - l) + 1 = l + (k - l + 1) by omega, join_right h]
    exact hq _ (by omega)

theorem straight_path {e : ℤ × ℤ} (he : unit e) (v : ℤ × ℤ) (m : ℕ) :
    IsLPath (fun k => v + k • e) m := by
  intro k _
  simpa only [add_nsmul, one_nsmul, add_assoc] using unit_adj he (v + k • e)

theorem straight_simple {e : ℤ × ℤ} (he : unit e) (v : ℤ × ℤ) (m : ℕ) :
    IsSimpleOn (fun k => v + k • e) m := by
  intro i _ j _ hij
  have h := add_left_cancel hij
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [Prod.smul_mk] at h <;> omega

end AhlbergHoffman.Ordinary.ConnectionAux
