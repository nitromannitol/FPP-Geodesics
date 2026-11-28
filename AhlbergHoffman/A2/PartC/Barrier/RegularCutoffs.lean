/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Sparse
public import AhlbergHoffman.A2.PartC.Barrier.Prefixes

/-! # Configuration-dependent simultaneous prefix cutoffs -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem regular_exists_distinct_prefix {g h : ℕ → ℤ × ℤ} (hne : g ≠ h) :
    ∃ m : ℕ, ¬ AgreeUpTo g h m := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, fun h => hi (h i le_rfl)⟩

/-- The cutoff statement for non-bigeodesic arms gives one cutoff for any finite collection of
such arms, above a prescribed depth. No measurable selection of the cutoff is needed. -/
theorem regular_exists_finite_prefix_exclusion {ω : Config} (hω : IsMetricConfig ω)
    {n : ℕ} (hn : 1 ≤ n) (G : Fin n → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ i, G i ω 0 ∈ rays ω 0) (hnot : ∀ i, G i ω 0 ∉ bigeodesicArms ω 0)
    (mmin : ℕ) : ∃ m R : ℕ, 1 ≤ m ∧ mmin ≤ m ∧
      ∀ i, ω ∉ canonicalPrefixBadEvent (G i) m R := by
  classical
  have hcut (i : Fin n) := exists_prefix_exclusion hω (hG i) (hnot i)
  choose mi Ri hmi hcuti using hcut
  let m := max mmin (Finset.univ.sup mi)
  let R := Finset.univ.sup Ri
  have hmle (i : Fin n) : mi i ≤ m :=
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hRle (i : Fin n) : Ri i ≤ R := Finset.le_sup (Finset.mem_univ i)
  refine ⟨m, R, (hmi ⟨0, hn⟩).trans (hmle _), le_max_left _ _, ?_⟩
  intro i
  rintro ⟨a, b, ha, hb, hthrough, q, hq, hlen, hprefix⟩
  have hRi : (Ri i : ℤ) ≤ (R : ℤ) := by exact_mod_cast hRle i
  apply hcuti i a b hthrough
    (by simpa only [sub_zero] using hRi.trans ha)
    (by simpa only [sub_zero] using hRi.trans hb) q hq
  exact ⟨(hmle i).trans hlen, fun k hk => hprefix k (hk.trans (hmle i))⟩

end AhlbergHoffman.A2.PartC.Barrier
