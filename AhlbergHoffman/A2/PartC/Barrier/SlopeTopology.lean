/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Angles
public import Mathlib.Topology.Order.IsLUB

/-! # One-sided sequences and adjacent gaps in a closed circular set -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

/-- At the right endpoint of a closed real set, either there is a strictly increasing
approximating sequence from the left or there is a last point before that endpoint. -/
theorem exists_increasing_sequence_or_left_gap {S : Set ℝ} (hSc : IsClosed S)
    {a b : ℝ} (ha : a ∈ S) (hab : a < b) :
    (∃ s : ℕ → ℝ, StrictMono s ∧ (∀ n, s n ∈ S ∩ Ico a b) ∧
      Tendsto s atTop (𝓝 b)) ∨
    ∃ c ∈ S, a ≤ c ∧ c < b ∧ ∀ t ∈ S, ¬ (c < t ∧ t < b) := by
  let T := S ∩ Ico a b
  have hTne : T.Nonempty := ⟨a, ha, le_rfl, hab⟩
  have hTb : BddAbove T := ⟨b, fun _ ht => ht.2.2.le⟩
  let c := sSup T
  have hcLUB : IsLUB T c := isLUB_csSup hTne hTb
  have hac : a ≤ c := hcLUB.1 ⟨ha, le_rfl, hab⟩
  have hcb : c ≤ b := hcLUB.2 fun _ ht => ht.2.2.le
  by_cases heq : c = b
  · have hbnot : b ∉ T := fun h => lt_irrefl b h.2.2
    obtain ⟨s, hs, _, hlim, hmem⟩ :=
      (heq ▸ hcLUB).exists_seq_strictMono_tendsto_of_notMem hbnot hTne
    exact Or.inl ⟨s, hs, hmem, hlim⟩
  · have hclt : c < b := hcb.lt_of_ne heq
    obtain ⟨s, _, _, hlim, hmem⟩ := hcLUB.exists_seq_monotone_tendsto hTne
    have hcS : c ∈ S := hSc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hmem n).1)
    refine Or.inr ⟨c, hcS, hac, hclt, fun t ht hbetween => ?_⟩
    exact (hcLUB.1 ⟨ht, hac.trans hbetween.1.le, hbetween.2⟩).not_gt hbetween.1

/-- The circular predecessor alternative, with the clockwise search confined to the half
circle opposite `p`. In the sequence case the order is the one required by the convergence
statement for monotone slope sequences. -/
theorem exists_clockwise_sequence_or_gap {K : Set Circle} (hK : IsClosed K)
    {p : Circle} (hneg : -p ∈ K) :
    (∃ s : ℕ → Circle, (∀ n, s n ∈ K) ∧
      (∀ n, ArgCCW (s n) (s (n + 1)) p) ∧
      (∀ n, Real.pi ≤ Circle.angleDiff p (s n)) ∧ Tendsto s atTop (𝓝 p)) ∨
    ∃ a ∈ K, a ≠ p ∧ Real.pi ≤ Circle.angleDiff p a ∧
      ∀ q ∈ K, ¬ ArgCCW a q p := by
  let f : ℝ → Circle := fun t => Circle.exp t * p
  have hf : Continuous f := Circle.exp.continuous.mul continuous_const
  have hπ : f Real.pi = -p := by
    apply Subtype.ext
    simp only [f, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I,
      Circle.coe_neg, neg_one_mul]
  have hstart : Real.pi ∈ f ⁻¹' K := by
    change f Real.pi ∈ K
    rw [hπ]
    exact hneg
  rcases exists_increasing_sequence_or_left_gap (hK.preimage hf) hstart
      (by linarith only [Real.pi_pos] : Real.pi < 2 * Real.pi) with
      ⟨t, htmono, htmem, htlim⟩ | ⟨c, hc, hcπ, hc2π, hgap⟩
  · have htangle (n : ℕ) : Circle.angleDiff p (f (t n)) = t n :=
      angleDiff_exp_mul p ⟨Real.pi_pos.le.trans (htmem n).2.1, (htmem n).2.2⟩
    refine Or.inl ⟨fun n => f (t n), fun n => (htmem n).1, ?_, ?_, ?_⟩
    · intro n
      apply ArgCCW.rotate
      apply argCCW_iff_angleDiff.mpr
      rw [htangle, htangle]
      exact ⟨Real.pi_pos.trans_le (htmem n).2.1, htmono (Nat.lt_succ_self n)⟩
    · intro n
      rw [htangle]
      exact (htmem n).2.1
    · have hlim := (hf.tendsto (2 * Real.pi)).comp htlim
      simpa only [f, Circle.exp_two_pi, one_mul, Function.comp_def] using hlim
  · have hcangle : Circle.angleDiff p (f c) = c :=
      angleDiff_exp_mul p ⟨Real.pi_pos.le.trans hcπ, hc2π⟩
    refine Or.inr ⟨f c, hc, ?_, ?_, fun q hq horder => ?_⟩
    · intro he
      have hz : Circle.angleDiff p (f c) = 0 := by
        rw [he]
        simp only [Circle.angleDiff, le_refl, ↓reduceIte, sub_self]
      rw [hcangle] at hz
      linarith only [hcπ, hz, Real.pi_pos]
    · rwa [hcangle]
    · have horder' := argCCW_iff_angleDiff.mp horder.rotate.rotate
      rw [hcangle] at horder'
      have hqmem : Circle.angleDiff p q ∈ f ⁻¹' K := by
        change Circle.exp (Circle.angleDiff p q) * p ∈ K
        rw [Circle.exp_angleDiff_mul]
        exact hq
      exact hgap _ hqmem ⟨horder'.2, Circle.angleDiff_lt_two_pi p q⟩

end AhlbergHoffman.A2.PartC.Barrier
