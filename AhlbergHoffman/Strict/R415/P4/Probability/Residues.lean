/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Hoeffding
import Mathlib.Tactic

/-! # Fixed-row concentration after splitting into independent residues -/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem residue_card_le {N : ℕ} (q : ℕ+) (r : Fin (q : ℕ))
    (s : Finset ℕ) (hs : s ⊆ range N) :
    (s.filter (fun i => i % (q : ℕ) = (r : ℕ))).card ≤ N / q + 1 := by
  classical
  rw [← card_range (N / q + 1)]
  apply card_le_card_of_injOn (fun i : ℕ => i / q)
    (t := range (N / q + 1))
  · intro i hi
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right
      ((mem_range.1 (hs (mem_filter.1 hi).1)).le)))
  · intro i hi j hj heq
    have hi' := (mem_filter.1 hi).2
    have hj' := (mem_filter.1 hj).2
    dsimp only at heq
    calc i = i % (q : ℕ) + (q : ℕ) * (i / q) := (Nat.mod_add_div i q).symm
      _ = j % (q : ℕ) + (q : ℕ) * (j / q) := by rw [hi', hj', heq]
      _ = j := Nat.mod_add_div j q

theorem residue_sum_eq (q : ℕ+) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ r : Fin (q : ℕ), ∑ i ∈ s.filter (fun i => i % (q : ℕ) = (r : ℕ)), f i) = ∑ i ∈ s, f i := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := s) (t := (univ : Finset (Fin (q : ℕ))))
    (g := fun i : ℕ => (⟨i % q, Nat.mod_lt i q.pos⟩ : Fin (q : ℕ)))
    (f := f) (fun _ _ => mem_univ _)
  simpa only [Fin.ext_iff] using h

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)

/-- The source's `2*q*exp(-ε²*N/(4*q*B²))` estimate, including an arbitrary
fixed omission set. Residue classes need not be independent of one another. -/
theorem fixed_row_hoeffding (q : ℕ+) {N : ℕ} (hN : (q : ℕ) ≤ N)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (B : ℝ≥0) (hB0 : 0 < B)
    (hB : ∀ i ω, |X i ω| ≤ B)
    (hind : ∀ r : Fin (q : ℕ), iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (r : ℕ)} => X i) Q)
    (s : Finset ℕ) (hs : s ⊆ range N) {ε : ℝ} (hε : 0 < ε) :
    Q {ω | ε * N < |∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂Q)|} ≤
      ENNReal.ofReal (2 * q * Real.exp (-ε ^ 2 * N / (4 * q * (B : ℝ) ^ 2))) := by
  classical
  let : IsProbabilityMeasure Q := (hind ⟨0, q.pos⟩).isProbabilityMeasure
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  have hNp : 0 < N := lt_of_lt_of_le q.pos hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  let Z i ω := X i ω - ∫ ω, X i ω ∂Q
  let a : ℝ := ε * N / q
  have ha : 0 < a := div_pos (mul_pos hε hNr) hq
  let S (r : Fin (q : ℕ)) := s.filter (fun i => i % (q : ℕ) = (r : ℕ))
  have hclass (r : Fin (q : ℕ)) : Q {ω | a < |∑ i ∈ S r, Z i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 * N / (4 * q * (B : ℝ) ^ 2))) := by
    by_cases he : (S r).Nonempty
    · have hi : iIndepFun (fun i : S r => X i) Q :=
        (hind r).precomp (g := fun i : S r => (⟨i, (mem_filter.1 i.property).2⟩ : {i : ℕ // i % (q : ℕ) = (r : ℕ)}))
          (fun _ _ h => Subtype.ext (congrArg (fun x : {i : ℕ // i % (q : ℕ) = (r : ℕ)} => x.val) h))
      have ht := independent_bounded_sum_tail Q (fun i : S r => X i) hi
        (fun i => hX i) B (fun i => hB i) ha.le
      have hc : (0 : ℝ) < (S r).card := by exact_mod_cast card_pos.2 he
      have hcard : ((S r).card : ℝ) ≤ 2 * N / q := by
        have hc' := residue_card_le q r s hs
        have hdiv : ((N / (q : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) / q := by
          rw [le_div_iff₀ hq]
          exact_mod_cast Nat.div_mul_le_self N (q : ℕ)
        have hnq : (q : ℝ) ≤ N := by exact_mod_cast hN
        have h1 : (1 : ℝ) ≤ N / q := (le_div_iff₀ hq).2 (by simpa using hnq)
        have hc'' : ((S r).card : ℝ) ≤ (N / (q : ℕ) : ℕ) + 1 := by exact_mod_cast hc'
        rw [mul_div_assoc]
        linarith only [hdiv, h1, hc'']
      have hexp : -a ^ 2 / (2 * (S r).card * (B : ℝ) ^ 2) ≤
          -ε ^ 2 * N / (4 * q * (B : ℝ) ^ 2) := by
        dsimp [a]
        apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (S r).card * (B : ℝ) ^ 2)
          (by positivity : (0 : ℝ) < 4 * q * (B : ℝ) ^ 2)).2
        have hcard' : ((S r).card : ℝ) * q ≤ 2 * N := (le_div_iff₀ hq).1 hcard
        field_simp
        nlinarith only [hcard']
      have ht' : Q {ω | a < |∑ i ∈ S r, Z i ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * (S r).card * (B : ℝ) ^ 2))) := by
        have hsum (ω : Ω) :
            (∑ i : S r, (X (i : ℕ) ω - ∫ ω, X (i : ℕ) ω ∂Q)) = ∑ i ∈ S r, Z i ω :=
          Finset.sum_coe_sort (S r) (fun i => Z i ω)
        simpa only [Fintype.card_coe, hsum] using ht
      exact ht'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by norm_num)))
    · have hz : S r = ∅ := not_nonempty_iff_eq_empty.1 he
      simp only [hz, sum_empty, abs_zero, not_lt_of_ge ha.le, ofPred_false, measure_empty,
        zero_le]
  have hincl : {ω | ε * N < |∑ i ∈ s, Z i ω|} ⊆
      ⋃ r : Fin (q : ℕ), {ω | a < |∑ i ∈ S r, Z i ω|} := by
    intro ω hω
    by_contra hnot
    have hall : ∀ r, |∑ i ∈ S r, Z i ω| ≤ a := by simpa only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] using hnot
    have hsum : |∑ r : Fin (q : ℕ), ∑ i ∈ S r, Z i ω| ≤ ∑ _ : Fin (q : ℕ), a :=
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r _ => hall r))
    rw [residue_sum_eq q s (fun i => Z i ω)] at hsum
    have heq : ∑ _ : Fin (q : ℕ), a = ε * N := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [a]; field_simp
    rw [heq] at hsum
    exact not_le_of_gt hω hsum
  calc Q {ω | ε * N < |∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂Q)|}
      ≤ Q (⋃ r : Fin (q : ℕ), {ω | a < |∑ i ∈ S r, Z i ω|}) := measure_mono hincl
    _ ≤ ∑ r : Fin (q : ℕ), Q {ω | a < |∑ i ∈ S r, Z i ω|} := measure_iUnion_fintype_le Q _
    _ ≤ ∑ _ : Fin (q : ℕ), ENNReal.ofReal (2 * Real.exp (-ε ^ 2 * N / (4 * q * (B : ℝ) ^ 2))) :=
      sum_le_sum (fun r _ => hclass r)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end AhlbergHoffman.Strict.R415.P4
