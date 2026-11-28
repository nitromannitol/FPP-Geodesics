/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerOrder

/-! # A measurable common index preserving strict inner order

For each requested depth, choose the least later index at which both
interval orders hold. The choice tends to infinity whenever the original
sequences are eventually ordered, so it preserves their prefix limits.
-/

@[expose] public section

open MeasureTheory Filter Set AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC

noncomputable def expectationInnerIndex (a b : Config → ℕ → ℤ × ℤ)
    (km kp : ℕ → Config → ℕ → ℤ × ℤ) (n : ℕ) : Config → ℕ :=
  RootedGapAux.firstNat (fun ω m => n ≤ m ∧
    TreeSBtw (a ω) (km m ω) (kp m ω) ∧ TreeSBtw (a ω) (kp m ω) (b ω))

theorem expectation_measurable_innerIndex (a b : Config → ℕ → ℤ × ℤ)
    (km kp : ℕ → Config → ℕ → ℤ × ℤ)
    (ha : ∀ k, Measurable fun ω => a ω k) (hb : ∀ k, Measurable fun ω => b ω k)
    (hkm : ∀ n k, Measurable fun ω => km n ω k)
    (hkp : ∀ n k, Measurable fun ω => kp n ω k) (n : ℕ) :
    Measurable (expectationInnerIndex a b km kp n) := by
  apply RootedGapAux.measurable_firstNat
  intro m
  by_cases hnm : n ≤ m
  · have heq : {ω | n ≤ m ∧ TreeSBtw (a ω) (km m ω) (kp m ω) ∧
        TreeSBtw (a ω) (kp m ω) (b ω)} =
      {ω | TreeSBtw (a ω) (km m ω) (kp m ω)} ∩
        {ω | TreeSBtw (a ω) (kp m ω) (b ω)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, hnm, true_and]
    rw [heq]
    exact (Barrier.measurableSet_treeSBtw a (km m) (kp m) ha (hkm m) (hkp m)).inter
      (Barrier.measurableSet_treeSBtw a (kp m) b ha (hkp m) hb)
  · have heq : {ω | n ≤ m ∧ TreeSBtw (a ω) (km m ω) (kp m ω) ∧
        TreeSBtw (a ω) (kp m ω) (b ω)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, hnm, false_and]
    rw [heq]
    exact MeasurableSet.empty

theorem expectation_innerIndex_spec {ω : Config} (hω : IsMetricConfig ω)
    (a b : Config → ℕ → ℤ × ℤ) (km kp : ℕ → Config → ℕ → ℤ × ℤ)
    (ha : a ω ∈ rays ω 0) (hb : b ω ∈ rays ω 0)
    (hkm : ∀ n, km n ω ∈ rays ω 0) (hkp : ∀ n, kp n ω ∈ rays ω 0)
    (hord : ∀ᶠ m in atTop, EndsCCW (a ω) (km m ω) (kp m ω) ∧
      EndsCCW (a ω) (kp m ω) (b ω)) (n : ℕ) :
    n ≤ expectationInnerIndex a b km kp n ω ∧
      EndsCCW (a ω) (km (expectationInnerIndex a b km kp n ω) ω)
        (kp (expectationInnerIndex a b km kp n ω) ω) ∧
      EndsCCW (a ω) (kp (expectationInnerIndex a b km kp n ω) ω) (b ω) := by
  have hex : ∃ m, n ≤ m ∧ TreeSBtw (a ω) (km m ω) (kp m ω) ∧
      TreeSBtw (a ω) (kp m ω) (b ω) := by
    obtain ⟨m, hnm, hm⟩ := ((eventually_ge_atTop n).and hord).exists
    exact ⟨m, hnm, treeSBtw_of_endsCCW hω ha (hkm m) (hkp m) hm.1,
      treeSBtw_of_endsCCW hω ha (hkp m) hb hm.2⟩
  have hs := RootedGapAux.firstNat_spec (fun ω m => n ≤ m ∧
    TreeSBtw (a ω) (km m ω) (kp m ω) ∧ TreeSBtw (a ω) (kp m ω) (b ω)) ω hex
  exact ⟨hs.1, Barrier.endsCCW_of_treeSBtw_at_root hω ha (hkm _) (hkp _) hs.2.1,
    Barrier.endsCCW_of_treeSBtw_at_root hω ha (hkp _) hb hs.2.2⟩

theorem expectation_innerIndex_tendsto {ω : Config}
    (a b : Config → ℕ → ℤ × ℤ) (km kp : ℕ → Config → ℕ → ℤ × ℤ)
    (hbound : ∀ n, n ≤ expectationInnerIndex a b km kp n ω) :
    Tendsto (fun n => expectationInnerIndex a b km kp n ω) atTop atTop :=
  tendsto_atTop_mono hbound tendsto_id

end AhlbergHoffman.A2.PartC
