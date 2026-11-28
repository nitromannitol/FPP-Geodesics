/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Uniqueness and choice of the ordered Palm sites

Proves the existence of site data by uniqueness of increasing integer enumerations fixing zero.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace PalmSystemAux

private theorem next_eq {α β : Type*} [LinearOrder β] {f : α → β} {x y : ℤ → α}
    (hx : StrictMono (fun n => f (x n))) (hy : StrictMono (fun n => f (y n)))
    (hr : range x = range y) {m n : ℤ} (h : x m = y n) : x (m + 1) = y (n + 1) := by
  obtain ⟨k, hk⟩ := hr.symm ▸ (mem_range_self (n + 1) : y (n + 1) ∈ range y)
  obtain ⟨j, hj⟩ := hr ▸ (mem_range_self (m + 1) : x (m + 1) ∈ range x)
  have hmk : m < k := hx.lt_iff_lt.mp (by rw [hk, h]; exact hy (by omega))
  have hnj : n < j := hy.lt_iff_lt.mp (by rw [hj, ← h]; exact hx (by omega))
  have hle : f (x (m + 1)) ≤ f (y (n + 1)) := by
    rw [← hk]
    exact hx.monotone (by omega)
  have hge : f (y (n + 1)) ≤ f (x (m + 1)) := by
    rw [← hj]
    exact hy.monotone (by omega)
  have he : m + 1 = k := hx.injective (by rw [hk]; exact le_antisymm hle hge)
  simpa [← he] using hk

/-- Increasing integer enumerations of the same set fixing zero coincide. -/
theorem orderedEnumeration_unique {S : Set Vertex} {x y : ℤ → Vertex}
    (hx : IsOrderedEnumeration S x) (hy : IsOrderedEnumeration S y) : x = y := by
  have hxm := strictMono_int_of_lt_succ hx.2.1
  have hym := strictMono_int_of_lt_succ hy.2.1
  have hr : range x = range y := hx.2.2.trans hy.2.2.symm
  have hp : ∀ n : ℕ, x n = y n := by
    intro n
    induction n with
    | zero => exact hx.1.trans hy.1.symm
    | succ n ih => exact next_eq hxm hym hr ih
  have hn : ∀ n : ℕ, x (-(n : ℤ)) = y (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using hx.1.trans hy.1.symm
    | succ n ih =>
      have hxr : StrictMono (fun k : ℤ => (show ℤᵒᵈ from (x (-k)).1)) :=
        fun a b hab => hxm (neg_lt_neg hab)
      have hyr : StrictMono (fun k : ℤ => (show ℤᵒᵈ from (y (-k)).1)) :=
        fun a b hab => hym (neg_lt_neg hab)
      have hrr : range (fun k => x (-k)) = range (fun k => y (-k)) := by
        have hrange (z : ℤ → Vertex) : range (fun k => z (-k)) = range z := by
          ext v
          constructor
          · rintro ⟨k, rfl⟩
            exact mem_range_self (-k)
          · rintro ⟨k, rfl⟩
            exact ⟨-k, by simp⟩
        rw [hrange, hr, hrange]
      simpa only [Nat.cast_add, Nat.cast_one] using next_eq hxr hyr hrr ih
  funext n
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hp n
  · exact hn n

end PalmSystemAux

theorem Route.F507 : Stmt.F507 := by
  classical
  intro P _ _ μ _ Q _ C _ J _ t₀ δ₀ γ _ H₀ _
  let X : Config → Slope → ℤ → Vertex := fun ω ρ =>
    if h : ∃ x, IsSiteEnumeration μ C J t₀ (H₀ : ℝ) ω ρ x then h.choose else fun _ => 0
  refine ⟨X, ?_⟩
  intro ω ρ x hx
  dsimp [X]
  rw [dite_eq_left ⟨x, hx⟩]
  exact PalmSystemAux.orderedEnumeration_unique (Exists.choose_spec ⟨x, hx⟩) hx

end AhlbergHoffman.A2.PartF
