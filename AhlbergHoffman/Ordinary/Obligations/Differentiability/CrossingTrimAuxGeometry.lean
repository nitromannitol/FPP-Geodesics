/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Chunk.Path

/-!
# Helper lemmas: trimming a lattice path to the narrow window

Source: Part I, Section 4 and (L1) ("trim the path at its first visit to `n`
and its last preceding visit to zero").

* `exists_trim`: a lattice path from column `0` to column `n` has indices `S ≤ T` with `x (z S) = 0`, `x (z T) = n` and
  `0 ≤ x ≤ n` on `[S, T]` (`T` the first visit to column `n`, `S` the last visit to column `0` up to `T`);
* `segCost_shift`: the cost of the shifted sequence `k ↦ z (S + k)` on `[0, l]` is the cost of `z` on `[S, S + l]`.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.CrossingTrimAux

open AhlbergHoffman.R413

/-- Trimming a lattice path from column `0` to column `n` at its first visit `T` to column `n` and its last visit `S`
to column `0` before `T`: on `[S, T]` the path stays in the strip `0 ≤ x ≤ n`. -/
theorem exists_trim {z : ℕ → ℤ × ℤ} {l n : ℕ} (hz : IsLPath z l) (h0 : (z 0).1 = 0) (hl : (z l).1 = n) :
    ∃ S T : ℕ, S ≤ T ∧ T ≤ l ∧ (z S).1 = 0 ∧ (z T).1 = n ∧
      ∀ k, S ≤ k → k ≤ T → 0 ≤ (z k).1 ∧ (z k).1 ≤ n := by
  classical
  have hstep : ∀ k < l, |(z (k + 1)).1 - (z k).1| ≤ 1 := fun k hk => by
    have := adj_fst_sub (hz k hk)
    exact_mod_cast this
  have hex : ∃ k, (z k).1 = n := ⟨l, hl⟩
  have hTl : Nat.find hex ≤ l := Nat.find_min' hex hl
  have hTn : (z (Nat.find hex)).1 = n := Nat.find_spec hex
  have hlt : ∀ k < Nat.find hex, (z k).1 ≠ n := fun k hk => Nat.find_min hex hk
  generalize Nat.find hex = T at hTl hTn hlt
  -- the path stays at or below column `n` up to the first visit `T`
  have hup : ∀ k ≤ T, (z k).1 ≤ n := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have h3 := hlt k (by omega)
      rw [abs_le] at h2
      omega
  have hST : Nat.findGreatest (fun k => (z k).1 = 0) T ≤ T := Nat.findGreatest_le T
  have hS0 : (z (Nat.findGreatest (fun k => (z k).1 = 0) T)).1 = 0 :=
    Nat.findGreatest_spec (P := fun k => (z k).1 = 0) (Nat.zero_le T) h0
  have hgt : ∀ k, Nat.findGreatest (fun k => (z k).1 = 0) T < k → k ≤ T → (z k).1 ≠ 0 :=
    fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest (fun k => (z k).1 = 0) T = S at hST hS0 hgt
  -- the path stays strictly right of column `0` on `(S, T]`
  have hpos : ∀ d, d < T - S → 1 ≤ (z (T - d)).1 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := hgt T (by omega) le_rfl
      rw [Nat.sub_zero]
      omega
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep (T - (d + 1)) (by omega)
      have h3 := hgt (T - (d + 1)) (by omega) (by omega)
      have e : T - (d + 1) + 1 = T - d := by omega
      rw [e, abs_le] at h2
      omega
  refine ⟨S, T, hST, hTl, hS0, hTn, fun k h1 h2 => ⟨?_, hup k h2⟩⟩
  rcases h1.eq_or_lt with h | h
  · rw [← h, hS0]
  · have := hpos (T - k) (by omega)
    have e : T - (T - k) = k := by omega
    rw [e] at this
    omega

/-- The cost of the shifted sequence `k ↦ z (S + k)` on `[0, l]` is the cost of `z` on `[S, S + l]`. -/
theorem segCost_shift (ω : Config) (z : ℕ → ℤ × ℤ) (S l : ℕ) :
    segCost ω (fun k => z (S + k)) 0 l = segCost ω z S (S + l) := by
  unfold segCost
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel_left]
  rfl

end AhlbergHoffman.Ordinary.CrossingTrimAux
