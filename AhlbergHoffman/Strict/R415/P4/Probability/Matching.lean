/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic

/-!
# Finite Hall inequalities and perfect matchings for two tilings

The infinite Hall theorem uses compactness of the finite matching sets.
The two injections are combined while preserving the allowed tile relation.
-/

public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

/-- Two finite Hall conditions yield a bijection using only allowed pairs. -/
theorem equiv_of_finite_hall {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → Finset β) (M : β → Finset α)
    (hrel : ∀ a b, b ∈ N a ↔ a ∈ M b)
    (hleft : ∀ s : Finset α, s.card ≤ (s.biUnion N).card)
    (hright : ∀ t : Finset β, t.card ≤ (t.biUnion M).card) :
    ∃ e : α ≃ β, ∀ a, e a ∈ N a := by
  classical
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hleft
  obtain ⟨g, hg, hgM⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective M).1 hright
  obtain ⟨e, he, heN⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg (fun a b => b ∈ N a) hfN
    (fun b => (hrel _ _).2 (hgM b))
  exact ⟨Equiv.ofBijective e he, heN⟩

/-- Equal tile areas force the finite Hall inequality. Boundary overlaps are
allowed on null sets, and only positive-area intersections count as edges. -/
theorem finite_hall_of_equal_area_nullMeasurable_tiles {X α β : Type*} [MeasurableSpace X]
    [Countable α] [Countable β] [DecidableEq β] (μ : Measure X) (A : α → Set X) (B : β → Set X)
    (hA : ∀ a, NullMeasurableSet (A a) μ)
    (hdisj : Pairwise (fun a a' => AEDisjoint μ (A a) (A a')))
    (hcover : ∀ᵐ x ∂μ, ∃ b, x ∈ B b) {v : ℝ≥0} (hv : 0 < v)
    (hareaA : ∀ a, μ (A a) = v) (hareaB : ∀ b, μ (B b) = v)
    (N : α → Finset β) (hN : ∀ a b, b ∈ N a ↔ μ (A a ∩ B b) ≠ 0) :
    ∀ s : Finset α, s.card ≤ (s.biUnion N).card := by
  classical
  have hnull : ∀ᵐ x ∂μ, ∀ a b, b ∉ N a → x ∉ A a ∩ B b := by
    apply ae_all_iff.2
    intro a
    apply ae_all_iff.2
    intro b
    by_cases hb : b ∈ N a
    · exact ae_of_all _ fun _ h => (h hb).elim
    · have hz : μ (A a ∩ B b) = 0 := by by_contra hz; exact hb ((hN a b).2 hz)
      exact (measure_eq_zero_iff_ae_notMem.1 hz).mono fun x hx _ => hx
  intro s
  have hincl : (⋃ a ∈ s, A a) ≤ᵐ[μ] (⋃ b ∈ s.biUnion N, B b) := by
    filter_upwards [hcover, hnull] with x hx hxnull
    intro hxA
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxA
    obtain ⟨b, hxb⟩ := hx
    have hb : b ∈ N a := by by_contra hb; exact hxnull a b hb ⟨hxa, hxb⟩
    exact mem_iUnion₂.2 ⟨b, Finset.mem_biUnion.2 ⟨a, ha, hb⟩, hxb⟩
  have harea : (s.card : ℝ≥0∞) * v ≤ ((s.biUnion N).card : ℝ≥0∞) * v := by
    calc (s.card : ℝ≥0∞) * v = μ (⋃ a ∈ s, A a) := by
          rw [measure_biUnion_finset₀ (fun a _ a' _ haa' => hdisj haa') (fun a _ => hA a)]
          simp only [hareaA, Finset.sum_const, nsmul_eq_mul]
      _ ≤ μ (⋃ b ∈ s.biUnion N, B b) := measure_mono_ae hincl
      _ ≤ ∑ b ∈ s.biUnion N, μ (B b) := measure_biUnion_finset_le _ _
      _ = ((s.biUnion N).card : ℝ≥0∞) * v := by simp only [hareaB, Finset.sum_const, nsmul_eq_mul]
  have hreal := ENNReal.toReal_mono (by finiteness) harea
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at hreal
  have hcard : (s.card : ℝ) ≤ (s.biUnion N).card :=
    (mul_le_mul_iff_of_pos_right (NNReal.coe_pos.2 hv)).1 hreal
  exact_mod_cast hcard

end AhlbergHoffman.Strict.R415.P4
