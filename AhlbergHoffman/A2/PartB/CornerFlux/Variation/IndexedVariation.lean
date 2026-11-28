/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of variation on a countable parameter set

Finite tuples of indices give a fixed countable supremum, even when the
parameter set and its ordering vary with the environment. The formula equals
the usual variation on the enumerated set, with repetitions permitted.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- A finite monotone tuple is a chain in the definition of variation. -/
theorem sum_fin_le_eVariationOn {α E : Type*} [LinearOrder α]
    [PseudoEMetricSpace E] {F : α → E} {s : Set α} {n : ℕ}
    {u : Fin (n + 1) → α} (hum : Monotone u) (hus : ∀ i, u i ∈ s) :
    ∑ i : Fin n, edist (F (u i.succ)) (F (u i.castSucc)) ≤ eVariationOn F s := by
  let v : ℕ → α := fun k => u ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  have hvm : Monotone v := fun _ _ hij => hum (min_le_min_right n hij)
  have hvs (k : ℕ) : v k ∈ s := hus _
  apply le_trans _ (eVariationOn.sum_le (f := F) (n := n) hvm hvs)
  apply le_of_eq
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  simp only [dite_eq_left hin, v, Nat.min_eq_left hin.le,
    Nat.min_eq_left (Nat.succ_le_of_lt hin)]
  rfl

/-- Variation between two bounds, computed from a countable enumeration. -/
noncomputable def indexedVariation (q C : ℕ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ p : (n : ℕ) × (Fin (n + 1) → ℕ),
    if Monotone (fun i => q (p.2 i)) ∧ ∀ i, q (p.2 i) ∈ Icc a b then
      ∑ i : Fin p.1, edist (C (p.2 i.succ)) (C (p.2 i.castSucc))
    else 0

/-- The finite-tuple formula retains exactly the ordinary variation. -/
theorem indexedVariation_eq_eVariationOn {q C : ℕ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ i, F (q i) = C i) (a b : ℝ) :
    indexedVariation q C a b = eVariationOn F (Set.range q ∩ Icc a b) := by
  unfold indexedVariation
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n, u⟩
    split_ifs with hu
    · let v : ℕ → ℝ := fun k => q (u ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩)
      have hvm : Monotone v := by
        intro i j hij
        exact hu.1 (min_le_min_right n hij)
      have hvs (k : ℕ) : v k ∈ Set.range q ∩ Icc a b :=
        ⟨⟨_, rfl⟩, hu.2 _⟩
      have hsum := eVariationOn.sum_le (f := F) (n := n) hvm hvs
      apply le_trans _ hsum
      apply le_of_eq
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      simp only [dite_eq_left hin, v, Nat.min_eq_left hin.le,
        Nat.min_eq_left (Nat.succ_le_of_lt hin), hF]
      rfl
    · exact bot_le
  · apply iSup_le
    rintro ⟨n, v, hvm, hvs⟩
    have hex (i : Fin (n + 1)) : ∃ j, q j = v i := (hvs i).1
    choose u hu using hex
    have hcond : Monotone (fun i => q (u i)) ∧ ∀ i, q (u i) ∈ Icc a b := by
      constructor
      · intro i j hij
        change q (u i) ≤ q (u j)
        rw [hu i, hu j]
        exact hvm hij
      · intro i
        rw [hu i]
        exact (hvs i).2
    apply le_trans _ (le_iSup (fun p : (n : ℕ) × (Fin (n + 1) → ℕ) =>
      if Monotone (fun i => q (p.2 i)) ∧ ∀ i, q (p.2 i) ∈ Icc a b then
        ∑ i : Fin p.1, edist (C (p.2 i.succ)) (C (p.2 i.castSucc)) else 0) ⟨n, u⟩)
    rw [ite_eq_left hcond]
    apply le_of_eq
    change (∑ i ∈ Finset.range n, edist (F (v (i + 1))) (F (v i))) = _
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    rw [← hF, ← hF, hu, hu]
    rfl

/-- Countably many measurable comparisons and coordinates give measurable
variation, without a fixed ordering of the enumeration indices. -/
theorem measurable_indexedVariation {Ω : Type*} [MeasurableSpace Ω]
    {q C : Ω → ℕ → ℝ} {a b : Ω → ℝ}
    (hq : ∀ i, Measurable (fun ω => q ω i))
    (hC : ∀ i, Measurable (fun ω => C ω i)) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω => indexedVariation (q ω) (C ω) (a ω) (b ω)) := by
  apply Measurable.iSup
  rintro ⟨n, u⟩
  have hm : MeasurableSet {ω | Monotone (fun i => q ω (u i))} := by
    apply Transfer.measurableSet_all
    intro i
    apply Transfer.measurableSet_all
    intro j
    exact Transfer.measurableSet_imp (Transfer.measurableSet_const_pred (i ≤ j))
      (measurableSet_le (hq (u i)) (hq (u j)))
  have hs : MeasurableSet {ω | ∀ i, q ω (u i) ∈ Icc (a ω) (b ω)} := by
    apply Transfer.measurableSet_all
    intro i
    exact (measurableSet_le ha (hq (u i))).inter (measurableSet_le (hq (u i)) hb)
  apply Measurable.ite (hm.inter hs) _ measurable_const
  exact Finset.measurable_fun_sum _
    (fun (i : Fin n) _ => (hC (u i.succ)).edist (hC (u i.castSucc)))

end AhlbergHoffman.A2.PartB.CornerFlux
