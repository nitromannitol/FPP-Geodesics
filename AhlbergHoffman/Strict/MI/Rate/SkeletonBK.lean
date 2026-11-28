/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.BK.Paths
public import Mathlib.Data.Finset.Powerset

/-!
# Union and BK bounds for bad skeleton portions

Endpoint sequences are fixed before testing configurations. The only probability premise is the
single-portion tail bound; no independence of adjacent portions is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

theorem measure_disjoint_portions_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {ι : Type*} [Fintype ι]
    (x y : ι → ℤ × ℤ) (s : ι → ℝ) (q : ℝ≥0∞)
    (hq : ∀ i, P {ω | (passageTime ω (x i) (y i) : ℝ) < s i} ≤ q) :
    P {ω | ∃ p : ∀ i, grid.Walk (x i) (y i),
      Pairwise (fun i j => Disjoint (BK.walkEdges (p i)) (BK.walkEdges (p j))) ∧
      ∀ i, (walkCost ω (p i) : ℝ) < s i} ≤ q ^ Fintype.card ι := by
  let e := Fintype.equivFin ι
  have hsub : {ω | ∃ p : ∀ i, grid.Walk (x i) (y i),
      Pairwise (fun i j => Disjoint (BK.walkEdges (p i)) (BK.walkEdges (p j))) ∧
      ∀ i, (walkCost ω (p i) : ℝ) < s i} ⊆
      {ω | ∃ p : ∀ k, grid.Walk (x (e.symm k)) (y (e.symm k)),
        Pairwise (fun k l => Disjoint (BK.walkEdges (p k)) (BK.walkEdges (p l))) ∧
        ∀ k, (walkCost ω (p k) : ℝ) < s (e.symm k)} := by
    rintro ω ⟨p, hd, hs⟩
    exact ⟨fun k => p (e.symm k), fun k l hkl => hd (fun he => hkl (e.symm.injective he)),
      fun k => hs (e.symm k)⟩
  refine (measure_mono hsub).trans ((BK.measure_exists_disjoint_walks_lt_le hP
    (x ∘ e.symm) (y ∘ e.symm) (s ∘ e.symm)).trans ?_)
  calc ∏ k, P {ω | (passageTime ω (x (e.symm k)) (y (e.symm k)) : ℝ) < s (e.symm k)}
      ≤ ∏ _k : Fin (Fintype.card ι), q := Finset.prod_le_prod fun k _ => hq _
    _ = q ^ Fintype.card ι := by simp

/-- Some prescribed `k` portions are cheap with pairwise disjoint edge witnesses. -/
def badPortionsEvent {m : ℕ} (x y : Fin m → ℤ × ℤ) (s : Fin m → ℝ) (k : ℕ) : Set Config :=
  {ω | ∃ J : Finset (Fin m), J.card = k ∧ ∃ p : ∀ i : J, grid.Walk (x i) (y i),
    Pairwise (fun i j => Disjoint (BK.walkEdges (p i)) (BK.walkEdges (p j))) ∧
    ∀ i : J, (walkCost ω (p i) : ℝ) < s i}

theorem measure_badPortionsEvent_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {m : ℕ}
    (x y : Fin m → ℤ × ℤ) (s : Fin m → ℝ) (k : ℕ) (q : ℝ≥0∞)
    (hq : ∀ i, P {ω | (passageTime ω (x i) (y i) : ℝ) < s i} ≤ q) :
    P (badPortionsEvent x y s k) ≤ (2 : ℝ≥0∞) ^ m * q ^ k := by
  classical
  let A (J : Finset (Fin m)) : Set Config :=
    {ω | J.card = k ∧ ∃ p : ∀ i : J, grid.Walk (x i) (y i),
      Pairwise (fun i j => Disjoint (BK.walkEdges (p i)) (BK.walkEdges (p j))) ∧
      ∀ i : J, (walkCost ω (p i) : ℝ) < s i}
  have hA J : P (A J) ≤ q ^ k := by
    by_cases hJ : J.card = k
    · have hsub : A J ⊆ {ω | ∃ p : ∀ i : J, grid.Walk (x i) (y i),
        Pairwise (fun i j => Disjoint (BK.walkEdges (p i)) (BK.walkEdges (p j))) ∧
        ∀ i : J, (walkCost ω (p i) : ℝ) < s i} := fun _ h => h.2
      have h := measure_disjoint_portions_le hP (fun i : J => x i) (fun i : J => y i)
        (fun i : J => s i) q (fun i => hq i)
      simpa only [Fintype.card_coe, hJ] using (measure_mono hsub).trans h
    · have heq : A J = ∅ := by ext ω; simp [A, hJ]
      rw [heq, measure_empty]
      exact bot_le
  have heq : badPortionsEvent x y s k = ⋃ J : Finset (Fin m), A J := by
    ext ω
    simp only [badPortionsEvent, A, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  calc P (⋃ J : Finset (Fin m), A J) ≤ ∑ J : Finset (Fin m), P (A J) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _J : Finset (Fin m), q ^ k := Finset.sum_le_sum fun J _ => hA J
    _ = (2 : ℝ≥0∞) ^ m * q ^ k := by simp [Fintype.card_finset, nsmul_eq_mul]

/-- Union over endpoint menus and over bad-index subsets. -/
theorem measure_exists_badPortions_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {Ξ : Type*} [Fintype Ξ] {m : ℕ}
    (x y : Ξ → Fin m → ℤ × ℤ) (s : Ξ → Fin m → ℝ) (k : ℕ) (q : ℝ≥0∞)
    (hq : ∀ ξ i, P {ω | (passageTime ω (x ξ i) (y ξ i) : ℝ) < s ξ i} ≤ q) :
    P (⋃ ξ, badPortionsEvent (x ξ) (y ξ) (s ξ) k) ≤
      (Fintype.card Ξ : ℝ≥0∞) * 2 ^ m * q ^ k := by
  calc P (⋃ ξ, badPortionsEvent (x ξ) (y ξ) (s ξ) k)
      ≤ ∑ ξ, P (badPortionsEvent (x ξ) (y ξ) (s ξ) k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ξ : Ξ, (2 : ℝ≥0∞) ^ m * q ^ k := Finset.sum_le_sum fun ξ _ =>
      measure_badPortionsEvent_le hP (x ξ) (y ξ) (s ξ) k q (hq ξ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end AhlbergHoffman.Strict.Rate
