/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Sparse
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! # The sparse maximum over all admissible site lists

Finite-family exhaustion takes place before environmental selection. This
maximum dominates in particular every nearest-neighbor path of at most `L` steps.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

def allListsMarkedMaximum {Ω : Type*} (I : GridSite → Ω → Bool) (L : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ S : Finset (List GridSite),
    (distinctMaximumMarkedCount I (S.filter (fun l => siteVisitLength 0 l ≤ L)) ω : ℝ≥0∞)

theorem distinctMaximumMarkedCount_mono {Ω : Type*} (I : GridSite → Ω → Bool)
    {S T : Finset (List GridSite)} (hST : S ⊆ T) (ω : Ω) :
    distinctMaximumMarkedCount I S ω ≤ distinctMaximumMarkedCount I T ω :=
  Finset.sup_mono (Finset.image_subset_image hST)

theorem allListsMarkedMaximum_le_iff {Ω : Type*} (I : GridSite → Ω → Bool) (L : ℕ)
    (ω : Ω) (b : ℝ≥0∞) : allListsMarkedMaximum I L ω ≤ b ↔
      ∀ l : List GridSite, siteVisitLength 0 l ≤ L → (markedCount I l.dedup ω : ℝ≥0∞) ≤ b := by
  classical
  constructor
  · intro hb l hl
    have hmem : l.dedup ∈ (({l} : Finset (List GridSite)).filter
        (fun l => siteVisitLength 0 l ≤ L)).image List.dedup :=
      mem_image.2 ⟨l, mem_filter.2 ⟨mem_singleton_self _, hl⟩, rfl⟩
    have hs := Finset.le_sup (f := fun l => markedCount I l ω) hmem
    exact ((Nat.cast_le.2 hs).trans (le_iSup (fun S : Finset (List GridSite) =>
      (distinctMaximumMarkedCount I (S.filter (fun l => siteVisitLength 0 l ≤ L)) ω : ℝ≥0∞)) {l})).trans hb
  · intro hb
    apply iSup_le
    intro S
    let A := (S.filter (fun l => siteVisitLength 0 l ≤ L)).image List.dedup
    by_cases hA : A.Nonempty
    · obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_sup A hA (fun l => markedCount I l ω)
      change ((A.sup (fun l => markedCount I l ω) : ℕ) : ℝ≥0∞) ≤ b
      rw [heq]
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
      exact hb l' (mem_filter.1 hl').2
    · have hz : A = ∅ := not_nonempty_iff_eq_empty.1 hA
      change ((A.sup (fun l => markedCount I l ω) : ℕ) : ℝ≥0∞) ≤ b
      rw [hz, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
      exact (show (0 : ℝ≥0∞) ≤ b from zero_le)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_allListsMarkedMaximum_le (Q : Measure Ω) [IsProbabilityMeasure Q]
    (I : GridSite → Ω → Bool) (hI : ∀ z, Measurable (I z)) (q : ℕ+)
    (col : GridSite → Fin (q : ℕ))
    (hind : ∀ r : Fin (q : ℕ), iIndepFun (fun z : {z : GridSite // col z = r} => I z) Q)
    (L : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z, Q {ω | I z ω = true} ≤ ENNReal.ofReal p) :
    (∫⁻ ω, allListsMarkedMaximum I L ω ∂Q) ≤
      ENNReal.ofReal ((q : ℝ) * (12 * (3 * Real.exp 1) ^ 2) *
        min ((L + 1 : ℕ) : ℝ)
          (min ((L + 1 : ℕ) * Real.sqrt p) (((L + 1 : ℕ) : ℝ) ^ 2 * p))) := by
  classical
  let f (S : Finset (List GridSite)) (ω : Ω) : ℝ≥0∞ :=
    distinctMaximumMarkedCount I (S.filter (fun l => siteVisitLength 0 l ≤ L)) ω
  have hfm (S) : Measurable (f S) := by
    simpa only [Function.comp_def, distinctMaximumMarkedCount, f] using
      (measurable_of_countable (f := fun m : ℕ => (m : ℝ≥0∞))).comp
        (measurable_maximumMarkedCount I hI ((S.filter (fun l => siteVisitLength 0 l ≤ L)).image List.dedup))
  have hdir : Directed (· ≤ ·) f := by
    intro S T
    refine ⟨S ∪ T, fun ω => ?_, fun ω => ?_⟩
    · apply Nat.cast_le.2
      apply distinctMaximumMarkedCount_mono
      exact filter_subset_filter _ (subset_union_left)
    · apply Nat.cast_le.2
      apply distinctMaximumMarkedCount_mono
      exact filter_subset_filter _ (subset_union_right)
  rw [show allListsMarkedMaximum I L = fun ω => ⨆ S, f S ω from rfl,
    lintegral_iSup_directed_of_measurable hfm hdir]
  apply iSup_le
  intro S
  have ht := sparse_list_estimate_distinct Q I hI q col hind
    (S.filter (fun l => siteVisitLength 0 l ≤ L)) (fun _ hl => (mem_filter.1 hl).2) hp0 hp
  have hEq := ofReal_integral_eq_lintegral_ofReal ht.1
    (ae_of_all Q fun ω => (Nat.cast_nonneg (distinctMaximumMarkedCount I
      (S.filter (fun l => siteVisitLength 0 l ≤ L)) ω) : (0 : ℝ) ≤ _))
  have hbound := ENNReal.ofReal_le_ofReal ht.2
  rw [hEq] at hbound
  simpa only [ENNReal.ofReal_natCast] using hbound

end AhlbergHoffman.Strict.R415.P4
