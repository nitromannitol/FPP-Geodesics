/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.ForkCountAux7
public import AhlbergHoffman.Bigeo.Part2.NoForkAux
public import AhlbergHoffman.Bigeo.Part2.NoForkAux3

/-!
# Absence of forks, helpers 4: the pathwise bound on `G_n`

On `G_n`, `(n/4) F_n ≤ ∑_{e ⊆ [-2n,2n]²} N_e(H_n)`, by `fork_count_le`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The vertices of the box `[-n, n]²`. -/
def boxF (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

theorem card_boxF (n : ℕ) : (boxF n).card = (2 * n + 1) ^ 2 := by
  simp only [boxF, Finset.card_product, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]; ring

theorem mem_boxF {n : ℕ} {x : ℤ × ℤ} : x ∈ boxF n ↔ |x.1| ≤ n ∧ |x.2| ≤ n := by
  simp only [boxF, Finset.mem_product, Finset.mem_Icc, abs_le]

/-- The event that `x` is an upper fork of a configuration in `Ω₀`. -/
def forkEvent (S : CanonicalData μ D₀) (J : Chart μ D₀) (x : ℤ × ℤ) : Set Config :=
  {ω | ω ∈ S.Ω₀ ∧ IsUpperFork J ω x}

open Classical in
theorem sum_indicator_fork {S : CanonicalData μ D₀} {J : Chart μ D₀} {ω : Config} (hω : ω ∈ S.Ω₀)
    (n : ℕ) :
    ∑ x ∈ boxF n, (forkEvent S J x).indicator (1 : Config → ℝ≥0∞) ω = ((((boxF n).filter fun x =>
      IsUpperFork J ω x).card : ℕ) : ℝ≥0∞) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : IsUpperFork J ω x
  · simp [forkEvent, hω, h]
  · simp [forkEvent, h]

open Classical in
/-- **The pathwise bound on `G_n`**: `n F_n ≤ 4 ∑_{e ⊆ [-2n,2n]²} N_e(H)`. -/
theorem pointwise_fork_bound {P : Measure Config} {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (b₀ : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    (Eb : Finset Edge)
    (hEb : ∀ e : Edge, (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) → e ∈ Eb)
    {ω : Config} (hω : ω ∈ GoodEvent S J b₀ n H) :
    (n : ℝ≥0∞) * ∑ x ∈ boxF n, (forkEvent S J x).indicator (1 : Config → ℝ≥0∞) ω ≤
      4 * ∑ e ∈ Eb, (edgeMult S J b₀ H ω e : ℝ≥0∞) := by
  obtain ⟨hΩ, hopp, hlab, hU, ht⟩ := hω
  have huniq := (hS.rayEvent.2.2.2 ω (S.Ω₀_subset_Ωray hΩ)).1
  have hfc := fork_count_le J ω b₀ n hn huniq hopp hlab hU
  rw [sum_indicator_fork hΩ]
  have hset : {x : ℤ × ℤ | |x.1| ≤ n ∧ |x.2| ≤ n ∧ IsUpperFork J ω x} =
      ↑((boxF n).filter fun x => IsUpperFork J ω x) := by
    ext x
    simp only [mem_ofPred_eq, Finset.coe_filter, mem_boxF]
    tauto
  rw [hset, Set.encard_coe_eq_coe_finsetCard] at hfc
  have h4 : (n : ℝ≥0∞) * ((((boxF n).filter fun x => IsUpperFork J ω x).card : ℕ) : ℝ≥0∞) ≤
      4 * ∑' e : Edge, if (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * n ∧ |w.2| ≤ 2 * n) ∧ b₀ ≤ ω e
        then ((edgeLabels J ω e).encard : ℝ≥0∞) else 0 := by
    have hc : ((((((boxF n).filter fun x => IsUpperFork J ω x).card : ℕ) : ℕ∞)) : ℝ≥0∞) =
        ((((boxF n).filter fun x => IsUpperFork J ω x).card : ℕ) : ℝ≥0∞) := by simp
    rw [hc] at hfc
    have e : (n : ℝ≥0∞) = 4 * ((n : ℝ≥0∞) / 4) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    calc (n : ℝ≥0∞) * _ = 4 * ((n : ℝ≥0∞) / 4 * _) := by rw [← mul_assoc, ← e]
      _ ≤ _ := by gcongr
  refine h4.trans ?_
  gcongr
  rw [tsum_eq_sum (s := Eb)]
  · refine Finset.sum_le_sum fun e he => ?_
    by_cases hc : (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧ b₀ ≤ ω e
    · rw [ite_eq_left hc]
      have : edgeMult S J b₀ H ω e = (edgeLabels J ω e).encard := by
        unfold edgeMult
        rw [ite_eq_left ⟨hΩ, fun w hw => ht w (hc.1 w hw).1 (hc.1 w hw).2, hc.2⟩]
      rw [this]
    · rw [ite_eq_right hc]; exact bot_le
  · intro e he
    rw [ite_eq_right]
    rintro hc
    exact he (hEb e hc.1)

end AhlbergHoffman.Bigeo.Part2
