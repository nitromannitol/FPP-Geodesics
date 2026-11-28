/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Infimum.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Approximation within a fixed upper sublevel

The sublevel `B` precedes the
approximation parameter. No infimum is assumed to be attained.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.P10

def InfimumContraction (S T : Set ℝ) (κ : ℝ) : Prop :=
  sInf (realMeanImage T) ≤ (κ : EReal) * sInf (realMeanImage S)

theorem exists_near_minimizer_below {S : Set ℝ} (hS : S.Nonempty) (hb : BddBelow S)
    {B : ℝ} (hB : sInf S < B) {t : ℝ} (ht : 0 < t) :
    ∃ β ∈ S, sInf S ≤ β ∧ β < sInf S + t ∧ β < B := by
  obtain ⟨β, hβ, hβlo, hβhi⟩ := exists_mem_lt_sInf_add hS hb
    (lt_min ht (sub_pos.mpr hB))
  exact ⟨β, hβ, hβlo, hβhi.trans_le (add_le_add_right (min_le_left _ _) _),
    by linarith only [hβhi, min_le_right t (B - sInf S)]⟩

theorem infimum_contraction_of_approximation {S T : Set ℝ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hbS : BddBelow S) (hbT : BddBelow T)
    {κ B : ℝ} (hκ : 0 ≤ κ) (hB : sInf S < B)
    (himprove : ∀ β ∈ S, β ≤ B → ∃ γ ∈ T, γ ≤ κ * β) :
    InfimumContraction S T κ := by
  have hreal : sInf T ≤ κ * sInf S := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hd : 0 < κ + 1 := by linarith only [hκ]
    obtain ⟨β, hβ, _, hβhi, hβB⟩ := exists_near_minimizer_below hS hbS hB
      (div_pos hε hd)
    obtain ⟨γ, hγ, hγβ⟩ := himprove β hβ hβB.le
    have ht := mul_le_mul_of_nonneg_left hβhi.le hκ
    have he : (κ + 1) * (ε / (κ + 1)) = ε := mul_div_cancel₀ ε hd.ne'
    have hpos := div_pos hε hd
    have hγlo := csInf_le hbT hγ
    nlinarith only [ht, he, hpos, hγβ, hγlo]
  unfold InfimumContraction
  rw [ereal_sInf_eq_coe hS hbS, ereal_sInf_eq_coe hT hbT, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.mpr hreal

/-- G7's fixed doubled initialization sublevel. The hypotheses are finite
EReal bounds, so emptiness cannot be hidden by the real empty-infimum value. -/
theorem infimum_contraction_of_doubled_bound {S T : Set ℝ} {l U κ : ℝ}
    (hlS : (l : EReal) ≤ sInf (realMeanImage S))
    (huS : sInf (realMeanImage S) ≤ (U : EReal))
    (hU : 0 < U) (hbT : BddBelow T) (hκ : 0 ≤ κ)
    (himprove : ∀ β ∈ S, β ≤ 2 * U → ∃ γ ∈ T, γ ≤ κ * β) :
    InfimumContraction S T κ := by
  obtain ⟨hS, hbS, _, _, hu⟩ := finite_real_infimum_of_bounds S l U hlS huS
  have hB : sInf S < 2 * U := by linarith only [hu, hU]
  obtain ⟨β, hβ, _, _, hβB⟩ := exists_near_minimizer_below hS hbS hB hU
  obtain ⟨γ, hγ, _⟩ := himprove β hβ hβB.le
  exact infimum_contraction_of_approximation hS ⟨γ, hγ⟩ hbS hbT hκ hB himprove

end AhlbergHoffman.Strict.R415.P10
