/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# Random-offset blocks

Facts about the blocks `cellBlock N U v` of the random-offset partition of `ℤ²` into
translates of the box `K_N`: the block at the origin, the partition property, and the bound on the
probability that two points are separated.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

private theorem cellBlocks_ediv_succ_eq (M x : ℤ) (hM : 0 < M) (h : ¬ M ∣ x + 1) :
    (x + 1) / M = x / M := by
  have h1 := Int.emod_nonneg x hM.ne'
  have h2 := Int.emod_lt_of_pos x hM
  have h3 : x % M + 1 < M := by
    rcases lt_or_eq_of_le (Int.add_one_le_of_lt h2) with h4 | h4
    · exact h4
    · exfalso; apply h
      refine ⟨x / M + 1, ?_⟩
      have := Int.mul_ediv_add_emod x M
      nlinarith
  have := (Int.ediv_emod_unique hM (a := x + 1) (b := M) (q := x / M) (r := x % M + 1)).2
    ⟨by have := Int.mul_ediv_add_emod x M; nlinarith, by omega, h3⟩
  exact this.1

private theorem cellBlocks_ediv_ne (M : ℤ) (hM : 0 < M) (u c : ℤ) :
    ∀ v : ℤ, u ≤ v → (u + c) / M ≠ (v + c) / M → ∃ t ∈ Finset.Ico u v, M ∣ t + c + 1 := by
  intro v hv
  induction v, hv using Int.leInduction with
  | base => intro h; exact absurd rfl h
  | succ v hv ih =>
    intro h
    by_cases hd : M ∣ v + c + 1
    · exact ⟨v, by simp; omega, hd⟩
    · have e := cellBlocks_ediv_succ_eq M (v + c) hM hd
      have : (u + c) / M ≠ (v + c) / M := by
        intro h'; apply h; rw [show v + 1 + c = v + c + 1 by ring, e]; exact h'
      obtain ⟨t, ht, hdt⟩ := ih this
      exact ⟨t, by simp at ht ⊢; omega, hdt⟩

private theorem cellBlocks_card_bad (N : ℕ) (u v : ℤ) (huv : u ≤ v) :
    ((Finset.Icc (-(N : ℤ)) N).filter
      fun a => (u - a + N) / (2 * N + 1) ≠ (v - a + N) / (2 * N + 1)).card ≤ (v - u).toNat := by
  have hM : (0 : ℤ) < 2 * N + 1 := by positivity
  calc _ ≤ ((Finset.Ico u v).biUnion fun t =>
        (Finset.Icc (-(N : ℤ)) N).filter fun a => (2 * (N : ℤ) + 1) ∣ t + (N - a) + 1).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter] at ha
        obtain ⟨t, ht, hd⟩ := cellBlocks_ediv_ne _ hM u (N - a) v huv
          (by rw [show u + (N - a) = u - a + N by ring, show v + (N - a) = v - a + N by ring];
              exact ha.2)
        exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨ha.1, hd⟩⟩
    _ ≤ ∑ t ∈ Finset.Ico u v,
        ((Finset.Icc (-(N : ℤ)) N).filter fun a => (2 * (N : ℤ) + 1) ∣ t + (N - a) + 1).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.Ico u v, 1 := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        have hd : (2 * (N : ℤ) + 1) ∣ a - b := by
          have := dvd_sub hb.2 ha.2
          convert this using 1; ring
        have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
    _ = (v - u).toNat := by simp

private theorem cellBlocks_card_bad' (N : ℕ) (u v : ℤ) :
    ((Finset.Icc (-(N : ℤ)) N).filter
      fun a => (u - a + N) / (2 * N + 1) ≠ (v - a + N) / (2 * N + 1)).card ≤ (|u - v|).toNat := by
  rcases le_total u v with h | h
  · have := cellBlocks_card_bad N u v h
    rwa [abs_of_nonpos (by omega), show -(u - v) = v - u by ring]
  · have := cellBlocks_card_bad N v u h
    rw [abs_of_nonneg (by omega)]
    convert this using 3
    exact ⟨Ne.symm, Ne.symm⟩

private theorem cellBlocks_origin_zero (N : ℕ) (U : ℤ × ℤ) (hU : U ∈ boxFinset N) :
    blockOrigin N U 0 = U := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc] at hU
  have h1 : ((0 : ℤ × ℤ).1 - U.1 + N) / (2 * N + 1) = 0 := Int.ediv_eq_zero_of_lt (by simp; omega)
    (by simp; omega)
  have h2 : ((0 : ℤ × ℤ).2 - U.2 + N) / (2 * N + 1) = 0 := Int.ediv_eq_zero_of_lt (by simp; omega)
    (by simp; omega)
  rw [blockOrigin, h1, h2]; simp

private theorem cellBlocks_origin_eq (N : ℕ) (U v u : ℤ × ℤ) (hu : u ∈ cellBlock N U v) :
    blockOrigin N U u = blockOrigin N U v := by
  simp only [cellBlock, Finset.mem_image, boxFinset, Finset.mem_product,
    Finset.mem_Icc] at hu
  obtain ⟨k, ⟨⟨hk1, hk2⟩, hk3, hk4⟩, rfl⟩ := hu
  have hM : (0 : ℤ) < 2 * N + 1 := by positivity
  have e : ∀ (q k1 : ℤ), -(N : ℤ) ≤ k1 → k1 ≤ N →
      ((2 * (N : ℤ) + 1) * q + k1 + N) / (2 * N + 1) = q := by
    intro q k1 h1 h2
    rw [show (2 * (N : ℤ) + 1) * q + k1 + N = (k1 + N) + (2 * (N : ℤ) + 1) * q by ring,
      Int.add_mul_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  have o1 : ((blockOrigin N U v + k).1 - U.1 + N) / (2 * N + 1) =
      (v.1 - U.1 + N) / (2 * N + 1) := by
    have : (blockOrigin N U v + k).1 - U.1 + N =
        (2 * (N : ℤ) + 1) * ((v.1 - U.1 + N) / (2 * N + 1)) + k.1 + N := by
      simp [blockOrigin]; ring
    rw [this, e _ _ hk1 hk2]
  have o2 : ((blockOrigin N U v + k).2 - U.2 + N) / (2 * N + 1) =
      (v.2 - U.2 + N) / (2 * N + 1) := by
    have : (blockOrigin N U v + k).2 - U.2 + N =
        (2 * (N : ℤ) + 1) * ((v.2 - U.2 + N) / (2 * N + 1)) + k.2 + N := by
      simp [blockOrigin]; ring
    rw [this, e _ _ hk3 hk4]
  calc blockOrigin N U (blockOrigin N U v + k)
      = U + (2 * (N : ℤ) + 1) • (((blockOrigin N U v + k).1 - U.1 + N) / (2 * N + 1),
          ((blockOrigin N U v + k).2 - U.2 + N) / (2 * N + 1)) := rfl
    _ = blockOrigin N U v := by rw [o1, o2]; rfl

open Classical in
private theorem cellBlocks_uniformBox_apply (N : ℕ) (S : Set (ℤ × ℤ)) :
    uniformBox N S =
      ((boxFinset N).card : ℝ≥0∞)⁻¹ * (((boxFinset N).filter (· ∈ S)).card : ℝ≥0∞) := by
  classical
  simp only [uniformBox, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := S)), smul_eq_mul]
  congr 1
  simp [Set.indicator_apply, Finset.sum_boole]

theorem cellBlock_facts_proof (N : ℕ) :
    (∀ U ∈ boxFinset N, cellBlock N U 0 = (boxFinset N).image (U + ·)) ∧
      (∀ U v u : ℤ × ℤ, u ∈ cellBlock N U v → cellBlock N U u = cellBlock N U v) ∧
      ∀ u v : ℤ × ℤ, uniformBox N {U | cellBlock N U u ≠ cellBlock N U v} ≤
        ((|u.1 - v.1| + |u.2 - v.2|).toNat : ℝ≥0∞) / (2 * N + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    simp [cellBlock, cellBlocks_origin_zero N U hU]
  · intro U v u hu
    simp only [cellBlock, cellBlocks_origin_eq N U v u hu]
  · intro u v
    classical
    rw [cellBlocks_uniformBox_apply]
    set M : ℕ := 2 * N + 1 with hMdef
    have hI : (Finset.Icc (-(N : ℤ)) N).card = M := by simp [hMdef]; omega
    have hK : (boxFinset N).card = M * M := by
      simp only [boxFinset, Finset.card_product, hI]
    set B1 := (Finset.Icc (-(N : ℤ)) N).filter
      fun a => (u.1 - a + N) / (2 * N + 1) ≠ (v.1 - a + N) / (2 * N + 1) with hB1
    set B2 := (Finset.Icc (-(N : ℤ)) N).filter
      fun a => (u.2 - a + N) / (2 * N + 1) ≠ (v.2 - a + N) / (2 * N + 1) with hB2
    have hsub : (boxFinset N).filter (· ∈ {U | cellBlock N U u ≠ cellBlock N U v})
        ⊆ B1 ×ˢ Finset.Icc (-(N : ℤ)) N ∪ Finset.Icc (-(N : ℤ)) N ×ˢ B2 := by
      intro U hU
      simp only [Finset.mem_filter, boxFinset, Finset.mem_product, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hU
      by_contra hn
      apply hU.2
      have e1 : (u.1 - U.1 + N) / (2 * N + 1) = (v.1 - U.1 + N) / (2 * N + 1) := by
        by_contra h
        exact hn (Finset.mem_union_left _ (Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hU.1.1, h⟩, Finset.mem_Icc.2 hU.1.2⟩))
      have e2 : (u.2 - U.2 + N) / (2 * N + 1) = (v.2 - U.2 + N) / (2 * N + 1) := by
        by_contra h
        exact hn (Finset.mem_union_right _ (Finset.mem_product.2
          ⟨Finset.mem_Icc.2 hU.1.1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hU.1.2, h⟩⟩))
      simp only [cellBlock, blockOrigin]
      rw [e1, e2]
    have hc : ((boxFinset N).filter
        (· ∈ {U | cellBlock N U u ≠ cellBlock N U v})).card ≤
        M * ((|u.1 - v.1|).toNat + (|u.2 - v.2|).toNat) := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_product, hI]
      have h1 := cellBlocks_card_bad' N u.1 v.1
      have h2 := cellBlocks_card_bad' N u.2 v.2
      nlinarith
    have hD : (|u.1 - v.1| + |u.2 - v.2|).toNat = (|u.1 - v.1|).toNat + (|u.2 - v.2|).toNat :=
      Int.toNat_add (abs_nonneg _) (abs_nonneg _)
    rw [hK, hD]
    have h0 : (M : ℝ≥0∞) ≠ 0 := by simp [hMdef]
    have ht : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hMe : (2 * (N : ℝ≥0∞) + 1) = M := by simp [hMdef]
    rw [hMe, div_eq_mul_inv]
    have hc' : ((((boxFinset N).filter
        (· ∈ {U | cellBlock N U u ≠ cellBlock N U v})).card : ℕ) : ℝ≥0∞) ≤
        (M : ℝ≥0∞) * (((|u.1 - v.1|).toNat + (|u.2 - v.2|).toNat : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hc
    have hinv := ENNReal.inv_mul_cancel h0 ht
    calc ((↑(M * M) : ℝ≥0∞))⁻¹ * _ ≤ ((↑(M * M) : ℝ≥0∞))⁻¹ *
          ((M : ℝ≥0∞) * (((|u.1 - v.1|).toNat + (|u.2 - v.2|).toNat : ℕ) : ℝ≥0∞)) := by
          exact mul_le_mul' le_rfl (by convert hc')
      _ = _ := by
          rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
          generalize (((|u.1 - v.1|).toNat + (|u.2 - v.2|).toNat : ℕ) : ℝ≥0∞) = D
          calc (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) * D)
              = ((M : ℝ≥0∞)⁻¹ * M) * (M : ℝ≥0∞)⁻¹ * D := by ring
            _ = _ := by rw [hinv, one_mul, mul_comm]
