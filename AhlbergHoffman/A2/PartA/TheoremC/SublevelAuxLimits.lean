/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Limits of nearby real sequences

Two real sequences that differ by an eventually arbitrarily small amount have the same limit
superior and limit inferior, including the degenerate unbounded cases.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

theorem real_liminf_eq_neg_limsup_neg (u : ℕ → ℝ) :
    liminf u atTop = -limsup (fun n => -u n) atTop := by
  rw [Filter.liminf_eq, Filter.limsup_eq, Real.sInf_def, neg_neg]
  congr 2
  ext a
  change _ ↔ -a ∈ {a | ∀ᶠ n in atTop, -u n ≤ a}
  simp only [mem_ofPred_eq, neg_le_neg_iff]

theorem real_limsup_eq_of_close {u v : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, |u n - v n| ≤ ε) :
    limsup u atTop = limsup v atTop := by
  have step : ∀ {u v : ℕ → ℝ}, (∀ ε > 0, ∀ᶠ n in atTop, |u n - v n| ≤ ε) →
      ∀ a, (∀ᶠ n in atTop, u n ≤ a) → ∀ ε > 0, ∀ᶠ n in atTop, v n ≤ a + ε := by
    intro u v h a ha ε hε
    filter_upwards [ha, h ε hε] with n h1 h2
    have := abs_le.1 h2
    linarith
  have h' : ∀ ε > 0, ∀ᶠ n in atTop, |v n - u n| ≤ ε := fun ε hε => by
    filter_upwards [h ε hε] with n hn
    rwa [abs_sub_comm]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  set A := {a | ∀ᶠ n in atTop, u n ≤ a}
  set B := {a | ∀ᶠ n in atTop, v n ≤ a}
  have hAB : ∀ a ∈ A, ∀ ε > 0, a + ε ∈ B := fun a ha ε hε => step h a ha ε hε
  have hBA : ∀ a ∈ B, ∀ ε > 0, a + ε ∈ A := fun a ha ε hε => step h' a ha ε hε
  by_cases hAe : A = ∅
  · have : B = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hne
      exact (hAe ▸ hBA b hb 1 one_pos : _ ∈ (∅ : Set ℝ))
    rw [hAe, this]
  have hBe : B ≠ ∅ := by
    intro hB
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hAe
    have := hAB a ha 1 one_pos
    rw [hB] at this
    exact this
  have hAn : A.Nonempty := nonempty_iff_ne_empty.2 hAe
  have hBn : B.Nonempty := nonempty_iff_ne_empty.2 hBe
  by_cases hbA : BddBelow A
  · have hbB : BddBelow B := by
      obtain ⟨m, hm⟩ := hbA
      refine ⟨m - 1, fun b hb => ?_⟩
      have := hm (hBA b hb 1 one_pos)
      linarith
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have : sInf A - ε ≤ sInf B := by
        refine le_csInf hBn fun b hb => ?_
        have := csInf_le hbA (hBA b hb ε hε)
        linarith
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have : sInf B - ε ≤ sInf A := by
        refine le_csInf hAn fun b hb => ?_
        have := csInf_le hbB (hAB b hb ε hε)
        linarith
      linarith
  · have hbB : ¬ BddBelow B := by
      rintro ⟨m, hm⟩
      refine hbA ⟨m - 1, fun a ha => ?_⟩
      have := hm (hAB a ha 1 one_pos)
      linarith
    rw [Real.sInf_of_not_bddBelow hbA, Real.sInf_of_not_bddBelow hbB]

theorem real_liminf_eq_of_close {u v : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, |u n - v n| ≤ ε) :
    liminf u atTop = liminf v atTop := by
  rw [real_liminf_eq_neg_limsup_neg, real_liminf_eq_neg_limsup_neg,
    real_limsup_eq_of_close (u := fun n => -u n) (v := fun n => -v n)]
  intro ε hε
  filter_upwards [h ε hε] with n hn
  have : -u n - -v n = -(u n - v n) := by ring
  rwa [this, abs_neg]

end AhlbergHoffman.A2.PartA
