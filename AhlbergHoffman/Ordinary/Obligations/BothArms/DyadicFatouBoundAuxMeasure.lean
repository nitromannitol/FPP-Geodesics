/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.DyadicFatouBoundAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ExpectedNextMarkExcess
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Helpers: the depth-`t` sum `X_t` and its expectation (13.1)

For an open interval `(α, β)` write `nextVal α β` for the array `Z` of the interval bound: at a mark with coefficient
in `(α, β)` that has a later mark with coefficient in `(α, β)`, the value `D ω j` at the next such mark `j`, and zero
elsewhere. The depth-`t` sum `X_t = ∑_{l < 2 ^ t} Z_{t,l}` is measurable and has expectation at most `kk (hi - lo)`
(Part I, Section 13).
-/

@[expose] public section

open MeasureTheory Filter Set Topology ENNReal

namespace AhlbergHoffman.Ordinary.DyadicFatouBoundAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The array `Z` of the interval bound, for the interval `(α, β)`. -/
noncomputable def nextVal (θ : Ω → Ω) (N : Set Ω) (σ : Ω → ℝ) (D : Ω → ℕ → ℝ) (α β : ℝ) : Ω → ℝ :=
  (N ∩ {ω | α < σ ω ∧ σ ω < β} ∩
      {ω | {j : ℕ | 0 < j ∧ θ^[j] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}}.Nonempty}).indicator
    (fun ω => D ω (sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}}))

/-- The depth-`t` sum `X_t = ∑_{l < 2 ^ t} Z_{t,l}` (in `ℝ≥0∞`, after `ofReal`). -/
noncomputable def depthSum (θ : Ω → Ω) (N : Set Ω) (σ : Ω → ℝ) (D : Ω → ℕ → ℝ) (lo hi : ℝ) (t : ℕ) :
    Ω → ℝ≥0∞ := fun ω =>
  ∑ l ∈ Finset.range (2 ^ t),
    ENNReal.ofReal (nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω)

/-- A countable intersection of conditions `ω ∈ S j` over the indices `j` satisfying `p j` is measurable. -/
theorem measurableSet_forall_imp {p : ℕ → Prop} {S : ℕ → Set Ω} (hS : ∀ j, MeasurableSet (S j)) :
    MeasurableSet {ω | ∀ j, p j → ω ∈ S j} := by
  classical
  have : {ω | ∀ j, p j → ω ∈ S j} = ⋂ j, (if p j then S j else Set.univ) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun j => ?_
    by_cases h : p j <;> simp [h]
  rw [this]
  exact MeasurableSet.iInter fun j => by by_cases h : p j <;> simp [h, hS j]

/-- The index of the first mark after time `0` in a measurable set `E` is measurable. -/
theorem measurable_nextMark {θ : Ω → Ω} (hθ : Measurable θ) {E : Set Ω} (hE : MeasurableSet E) :
    Measurable fun ω => sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E} := by
  refine measurable_to_countable' fun k => ?_
  have hmem : ∀ j, MeasurableSet {ω | θ^[j] ω ∈ E} := fun j => (hθ.iterate j) hE
  have hpre : (fun ω => sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E}) ⁻¹' {k} =
      ({ω | 0 < k ∧ θ^[k] ω ∈ E} ∩ {ω | ∀ j, (j < k ∧ 0 < j) → ω ∈ {ω | θ^[j] ω ∈ E}ᶜ}) ∪
        ({ω | k = 0} ∩ {ω | ∀ j, 0 < j → ω ∈ {ω | θ^[j] ω ∈ E}ᶜ}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hne : {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E}.Nonempty
      · left
        have h1 := Nat.sInf_mem hne
        rw [h] at h1
        refine ⟨⟨h1.1, h1.2⟩, fun j ⟨hj, hj0⟩ hjE => ?_⟩
        have := Nat.sInf_le (show j ∈ {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E} from ⟨hj0, hjE⟩)
        omega
      · right
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at h
        refine ⟨h.symm, fun j hj hjE => ?_⟩
        have : j ∈ {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E} := ⟨hj, hjE⟩
        rw [hne] at this
        exact this
    · rintro (⟨⟨hk0, hkE⟩, hlt⟩ | ⟨hk, hall⟩)
      · have hne : {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E}.Nonempty := ⟨k, hk0, hkE⟩
        apply le_antisymm
        · exact Nat.sInf_le ⟨hk0, hkE⟩
        · by_contra hlt'
          push Not at hlt'
          have := Nat.sInf_mem hne
          exact hlt _ ⟨hlt', this.1⟩ this.2
      · have : {j : ℕ | 0 < j ∧ θ^[j] ω ∈ E} = ∅ := by
          ext j
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun hj => hall j hj
        rw [this, Nat.sInf_empty, hk]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
  · by_cases hk : 0 < k
    · simp only [hk, true_and]
      exact hmem k
    · simp [hk]
  · exact measurableSet_forall_imp fun j => (hmem j).compl
  · by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  · exact measurableSet_forall_imp fun j => (hmem j).compl

/-- The array `Z` of the interval bound is measurable. -/
theorem measurable_nextVal {θ : Ω → Ω} (hθ : Measurable θ) {N : Set Ω} (hN : MeasurableSet N) {σ : Ω → ℝ}
    (hσ : Measurable σ) {D : Ω → ℕ → ℝ} (hD : ∀ j : ℕ, Measurable fun ω => D ω j) (α β : ℝ) :
    Measurable (nextVal θ N σ D α β) := by
  have hE : MeasurableSet (N ∩ {ω | α < σ ω ∧ σ ω < β}) :=
    hN.inter ((measurableSet_lt measurable_const hσ).inter (measurableSet_lt hσ measurable_const))
  unfold nextVal
  refine Measurable.indicator ?_ ?_
  · have hn := measurable_nextMark hθ hE
    have hprod : Measurable (fun p : Ω × ℕ => D p.1 p.2) :=
      measurable_from_prod_countable_left fun j => hD j
    exact hprod.comp (measurable_id.prodMk hn)
  · refine hE.inter ?_
    have : {ω | {j : ℕ | 0 < j ∧ θ^[j] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}}.Nonempty} =
        ⋃ j : ℕ, {ω | 0 < j ∧ θ^[j] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}} := by
      ext ω
      simp [Set.Nonempty]
    rw [this]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : 0 < j
    · simp only [hj, true_and]
      exact (hθ.iterate j) hE
    · simp [hj]

theorem measurable_depthSum {θ : Ω → Ω} (hθ : Measurable θ) {N : Set Ω} (hN : MeasurableSet N) {σ : Ω → ℝ}
    (hσ : Measurable σ) {D : Ω → ℕ → ℝ} (hD : ∀ j : ℕ, Measurable fun ω => D ω j) (lo hi : ℝ) (t : ℕ) :
    Measurable (depthSum θ N σ D lo hi t) := by
  unfold depthSum
  exact Finset.measurable_sum _ fun l _ =>
    ENNReal.measurable_ofReal.comp (measurable_nextVal hθ hN hσ hD _ _)

/-- The expectation of the depth-`t` sum is at most `kk (hi - lo)`, for every depth: this is the interval bound
applied to each of the `2 ^ t` intervals, whose lengths add up to `hi - lo`. -/
theorem lintegral_depthSum_le (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (N : Set Ω) (hN : MeasurableSet N) (σ : Ω → ℝ)
    (hσ : Measurable σ) (D : Ω → ℕ → ℝ) (hD : ∀ j : ℕ, Measurable fun ω => D ω j) (hD0 : ∀ ω j, 0 ≤ D ω j)
    (lo hi kk : ℝ) (hlh : lo ≤ hi) (hkk : 0 ≤ kk)
    (A : ℝ → ℝ → Ω → ℕ → ℕ → ℝ)
    (hA : ∀ α β ω i j l, i ≤ j → j ≤ l → A α β ω i j + A α β ω j l = A α β ω i l)
    (hlin : ∀ α β : ℝ, lo ≤ α → α ≤ β → β ≤ hi → ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N' i j : ℕ, i ≤ j → j ≤ N' → A α β ω i j ≤ ((j - i : ℕ) : ℝ) * (kk * (β - α)) + N' * ε N')
    (hbound : ∀ α β : ℝ, lo ≤ α → α ≤ β → β ≤ hi → ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N →
      α < σ (θ^[i] ω) → σ (θ^[i] ω) < β → α < σ (θ^[j] ω) → σ (θ^[j] ω) < β →
        D (θ^[i] ω) (j - i) ≤ A α β ω i j) (t : ℕ) :
    ∫⁻ ω, depthSum θ N σ D lo hi t ω ∂P ≤ ENNReal.ofReal (kk * (hi - lo)) := by
  have hterm : ∀ l ∈ Finset.range (2 ^ t),
      ∫⁻ ω, ENNReal.ofReal (nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω) ∂P ≤
        ENNReal.ofReal (kk * (dyadicPt lo hi t (l + 1) - dyadicPt lo hi t l)) := by
    intro l hl
    have hl' : l + 1 ≤ 2 ^ t := Finset.mem_range.1 hl
    have hα := lo_le_dyadicPt hlh t l
    have hαβ := dyadicPt_le_succ hlh t l
    have hβ := dyadicPt_le_hi hlh t (l + 1) hl'
    exact lintegral_ofReal_next_mark_le P θ hθ N hN σ hσ D hD hD0 (dyadicPt lo hi t l)
      (dyadicPt lo hi t (l + 1)) (A (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)))
      (hA _ _) (kk * (dyadicPt lo hi t (l + 1) - dyadicPt lo hi t l))
      (mul_nonneg hkk (sub_nonneg.2 hαβ)) (hlin _ _ hα hαβ hβ) (hbound _ _ hα hαβ hβ)
  unfold depthSum
  rw [lintegral_finsetSum (Finset.range (2 ^ t))
    (f := fun l ω => ENNReal.ofReal (nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω))
    fun l _ => ENNReal.measurable_ofReal.comp (measurable_nextVal hθ.measurable hN hσ hD _ _)]
  calc ∑ l ∈ Finset.range (2 ^ t),
        ∫⁻ ω, ENNReal.ofReal (nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω) ∂P
      ≤ ∑ l ∈ Finset.range (2 ^ t), ENNReal.ofReal (kk * (dyadicPt lo hi t (l + 1) - dyadicPt lo hi t l)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ l ∈ Finset.range (2 ^ t), kk * (dyadicPt lo hi t (l + 1) - dyadicPt lo hi t l)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro l hl
        have hl' : l + 1 ≤ 2 ^ t := Finset.mem_range.1 hl
        exact mul_nonneg hkk (sub_nonneg.2 (dyadicPt_le_succ hlh t l))
    _ = ENNReal.ofReal (kk * (hi - lo)) := by
        rw [← Finset.mul_sum, sum_dyadicPt_sub]

end AhlbergHoffman.Ordinary.DyadicFatouBoundAux
