/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareSelection

/-! # Removing repetitions from a countable measurable enumeration -/

@[expose] public section
open MeasureTheory Set
namespace AhlbergHoffman.A2.PartF.JumpFluxAux

theorem exists_deduplicated_domains (dom : ℕ → Set Config) (f : ℕ → Config → Slope)
    (hdom : ∀ n, MeasurableSet (dom n)) (hf : ∀ n, Measurable (f n)) :
    ∃ d : ℕ → Set Config, (∀ n, MeasurableSet (d n)) ∧
      (∀ ω s, (∃ n, ω ∈ d n ∧ f n ω = s) ↔ ∃ n, ω ∈ dom n ∧ f n ω = s) ∧
      ∀ ω m n, ω ∈ d m → ω ∈ d n → f m ω = f n ω → m = n := by
  classical
  let d : ℕ → Set Config := fun n => dom n \ ⋃ m < n, dom m ∩ {ω | f m ω = f n ω}
  have hdm (n : ℕ) : MeasurableSet (d n) :=
    (hdom n).diff (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      (hdom m).inter (measurableSet_eq_fun (hf m) (hf n)))
  refine ⟨d, hdm, ?_, ?_⟩
  · intro ω s
    constructor
    · rintro ⟨n, hn, he⟩
      exact ⟨n, hn.1, he⟩
    · intro h
      let n := Nat.find h
      have hn : ω ∈ dom n ∧ f n ω = s := Nat.find_spec h
      refine ⟨n, ⟨hn.1, ?_⟩, hn.2⟩
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_exists]
      intro m hm hmem
      exact Nat.find_min h hm ⟨hmem.1, hmem.2.trans hn.2⟩
  · intro ω m n hm hn he
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim (hn.2 (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨h, hm.1, he⟩⟩))
    · exact h
    · exact False.elim (hm.2 (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨h, hn.1, he.symm⟩⟩))

end AhlbergHoffman.A2.PartF.JumpFluxAux
