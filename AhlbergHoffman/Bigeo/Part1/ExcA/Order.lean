/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.BranchAux
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Isolation and splitting for branching labels

A subset of the real line without three ordered points has rational intervals isolating
each point. Distinct rays have suffixes with a common root and distinct next vertices.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open MeasureTheory Filter Set
open scoped Topology

theorem eq_or_eq_of_no_three {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False)
    {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_contra hn
  have hca : c ≠ a := fun h => hn (Or.inl h)
  have hcb : c ≠ b := fun h => hn (Or.inr h)
  rcases lt_or_gt_of_ne hab with hab | hab
  · rcases lt_or_gt_of_ne hca with hca | hca
    · exact hS c hc a ha b hb hca hab
    · rcases lt_or_gt_of_ne hcb with hcb | hcb
      · exact hS a ha c hc b hb hca hcb
      · exact hS a ha b hb c hc hab hcb
  · rcases lt_or_gt_of_ne hcb with hcb | hcb
    · exact hS c hc b hb a ha hcb hab
    · rcases lt_or_gt_of_ne hca with hca | hca
      · exact hS b hb c hc a ha hcb hca
      · exact hS b hb a ha c hc hab hca

theorem exists_rat_interval_unique {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False)
    {a : ℝ} (ha : a ∈ S) :
    ∃ l u : ℚ, (l : ℝ) < a ∧ a < u ∧ ∀ b ∈ S, (l : ℝ) < b → b < u → b = a := by
  classical
  by_cases hex : ∃ b ∈ S, b ≠ a
  · obtain ⟨b, hb, hba⟩ := hex
    rcases lt_or_gt_of_ne hba with hba | hba
    · obtain ⟨l, hbl, hla⟩ := exists_rat_btwn hba
      obtain ⟨u, hau, -⟩ := exists_rat_btwn (show a < a + 1 by linarith)
      refine ⟨l, u, hla, hau, fun c hc hl hu => ?_⟩
      rcases eq_or_eq_of_no_three hS ha hb hc (ne_of_gt hba) with h | rfl
      · exact h
      · linarith
    · obtain ⟨l, -, hla⟩ := exists_rat_btwn (show a - 1 < a by linarith)
      obtain ⟨u, hau, hub⟩ := exists_rat_btwn hba
      refine ⟨l, u, hla, hau, fun c hc hl hu => ?_⟩
      rcases eq_or_eq_of_no_three hS ha hb hc (ne_of_lt hba) with h | rfl
      · exact h
      · linarith
  · obtain ⟨l, -, hla⟩ := exists_rat_btwn (show a - 1 < a by linarith)
    obtain ⟨u, hau, -⟩ := exists_rat_btwn (show a < a + 1 by linarith)
    exact ⟨l, u, hla, hau, fun b hb _ _ => by_contra fun h => hex ⟨b, hb, h⟩⟩

theorem branching_suffix {ω : Config} {x : ℤ × ℤ} {g h : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (hh : h ∈ rays ω x) (hne : g ≠ h) :
    ∃ j, g j = h j ∧ g (j + 1) ≠ h (j + 1) := by
  classical
  have hex : ∃ n, g n ≠ h n := Function.ne_iff.1 hne
  let n := Nat.find hex
  have hn : g n ≠ h n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by intro e; exact hn (by rw [e, hg.1, hh.1])
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨j, ?_, ?_⟩
  · exact not_not.1 (Nat.find_min hex (by omega))
  · simpa only [hj, Nat.succ_eq_add_one] using hn

theorem busemannLinearTo_suffix {ω : Config} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (j : ℕ) :
    BusemannLinearTo ω (fun n => g (j + n)) ρ := by
  obtain ⟨B, hB, hl⟩ := h
  exact ⟨B, fun x y => (hB x y).comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat j), hl⟩

end AhlbergHoffman.Bigeo.Part1
