/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing

/-!
# Crossing orbit structure

The predecessor and successor contour steps are
inverse on crossings. Integer iteration preserves crossings, the environment
and level; directed corner pairs determine their cells.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace OneCornerCrossingAux

variable {A : Config → Vertex → ℝ} {ξ : State}

theorem regular_of_crossing (hξ : IsCrossing A ξ) (x : Vertex) : A ξ.ω x ≠ ξ.s :=
  fun h => hξ.1 ⟨x, h⟩

theorem crossing_next (hξ : IsCrossing A ξ) : IsCrossing A (crossNext A ξ) :=
  ⟨hξ.1, isOutgoing_predData (regular_of_crossing hξ) hξ.2⟩

theorem crossing_prev (hξ : IsCrossing A ξ) : IsCrossing A (crossPrev A ξ) :=
  ⟨hξ.1, isOutgoing_succData (regular_of_crossing hξ) hξ.2⟩

theorem next_prev (hξ : IsCrossing A ξ) : crossNext A (crossPrev A ξ) = ξ := by
  have h := predData_succData (regular_of_crossing hξ) hξ.2
  obtain ⟨ω, s, q, i⟩ := ξ
  change State.mk ω s (predData (A ω) s (succData (A ω) s (q, i))).1
    (predData (A ω) s (succData (A ω) s (q, i))).2 = State.mk ω s q i
  rw [h]

theorem prev_next (hξ : IsCrossing A ξ) : crossPrev A (crossNext A ξ) = ξ := by
  have h := succData_predData (regular_of_crossing hξ) hξ.2
  obtain ⟨ω, s, q, i⟩ := ξ
  change State.mk ω s (succData (A ω) s (predData (A ω) s (q, i))).1
    (succData (A ω) s (predData (A ω) s (q, i))).2 = State.mk ω s q i
  rw [h]

theorem next_iterate_structure (hξ : IsCrossing A ξ) (k : ℕ) :
    IsCrossing A ((crossNext A)^[k] ξ) ∧
      ((crossNext A)^[k] ξ).ω = ξ.ω ∧ ((crossNext A)^[k] ξ).s = ξ.s := by
  induction k with
  | zero => exact ⟨hξ, rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨crossing_next ih.1, ih.2⟩

theorem prev_iterate_structure (hξ : IsCrossing A ξ) (k : ℕ) :
    IsCrossing A ((crossPrev A)^[k] ξ) ∧
      ((crossPrev A)^[k] ξ).ω = ξ.ω ∧ ((crossPrev A)^[k] ξ).s = ξ.s := by
  induction k with
  | zero => exact ⟨hξ, rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨crossing_prev ih.1, ih.2⟩

theorem at_structure (hξ : IsCrossing A ξ) (n : ℤ) :
    IsCrossing A (crossAt A ξ n) ∧
      (crossAt A ξ n).ω = ξ.ω ∧ (crossAt A ξ n).s = ξ.s := by
  cases n with
  | ofNat n => exact next_iterate_structure hξ n
  | negSucc n => exact prev_iterate_structure hξ (n + 1)

theorem at_add_one (hξ : IsCrossing A ξ) (n : ℤ) :
    crossAt A ξ (n + 1) = crossNext A (crossAt A ξ n) := by
  cases n with
  | ofNat n =>
    change (crossNext A)^[n + 1] ξ = crossNext A ((crossNext A)^[n] ξ)
    exact Function.iterate_succ_apply' _ _ _
  | negSucc n =>
    cases n with
    | zero => exact (next_prev hξ).symm
    | succ n =>
      change (crossPrev A)^[n + 1] ξ = crossNext A ((crossPrev A)^[n + 2] ξ)
      calc
        _ = crossNext A (crossPrev A ((crossPrev A)^[n + 1] ξ)) :=
          (next_prev (prev_iterate_structure hξ (n + 1)).1).symm
        _ = _ := congrArg (crossNext A) (Function.iterate_succ_apply' _ (n + 1) ξ).symm

theorem corner_pair_determines_cell {q q' : Vertex} {i i' : Fin 4}
    (h1 : corner q i = corner q' i') (h2 : corner q (i + 1) = corner q' (i' + 1)) :
    q = q' ∧ i = i' := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨q1', q2'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp [corner] at h1 h2 ⊢ <;> omega

end OneCornerCrossingAux

theorem Route.F139 : Stmt.F139 := by
  intro A ξ hξ
  refine ⟨OneCornerCrossingAux.at_structure hξ, ?_, ?_⟩
  · intro n k
    induction k with
    | zero => simp only [Nat.cast_zero, add_zero, Function.iterate_zero, id_eq]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, OneCornerCrossingAux.at_add_one hξ,
        ih, Function.iterate_succ_apply']
  · intro m n h
    have he := OneCornerCrossingAux.corner_pair_determines_cell
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hm := OneCornerCrossingAux.at_structure hξ m
    have hn := OneCornerCrossingAux.at_structure hξ n
    cases hcm : crossAt A ξ m
    cases hcn : crossAt A ξ n
    simp only [hcm, hcn] at he hm hn ⊢
    congr 1
    · exact hm.2.1.trans hn.2.1.symm
    · exact hm.2.2.trans hn.2.2.symm
    · exact he.1
    · exact he.2

end AhlbergHoffman.A2.PartF
