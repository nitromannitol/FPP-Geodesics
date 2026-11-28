/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Order.Variation

/-!
# Reducing variation in a finite class to a pair of its members
-/

public section

open Set

namespace AhlbergHoffman.A2.EndBoundary

/-- Busemann values in a cyclically ordered family have no strict four-term alternation. -/
lemma classVariation_no_alternation {ω : Config} (hω : IsMetricConfig ω) {n : ℕ}
    (g : Fin n → ℕ → ℤ × ℤ) (B : Fin n → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hg : ∀ i, g i ∈ rays ω (g i 0)) (hB : ∀ i, IsBusemann ω (g i) (B i))
    (hccw : ∀ i j k, i < j → j < k → EndsCCW (g i) (g j) (g k)) (x y : ℤ × ℤ) :
    PartA.NoStrictFourAlternation (fun i => B i x y) := by
  intro p i j k l s hij hjk hkl
  let ix : Fin 4 → Fin n := ![finCycle p i, finCycle p j, finCycle p k, finCycle p l]
  have hr : ∀ a, g (ix a) ∈ rays ω (g (ix a) 0) := fun a => hg (ix a)
  have hb : ∀ a, IsBusemann ω (g (ix a)) (B (ix a)) := fun a => hB (ix a)
  have h012 : EndsCCW (g (ix 0)) (g (ix 1)) (g (ix 2)) := by
    exact PartA.endsCCW_finCycle_family hccw p i j k hij hjk
  have h023 : EndsCCW (g (ix 0)) (g (ix 2)) (g (ix 3)) := by
    exact PartA.endsCCW_finCycle_family hccw p i k l (hij.trans hjk) hkl
  exact PartA.not_busemann_alternate hω hr h012 h023 hb x y s

/-- A nonempty finite cyclic list has variation at most twice the difference of two of its values. -/
lemma classVariation_list_le_pair {α : Type*} {ω : Config} (hω : IsMetricConfig ω)
    (H : α → ℤ × ℤ → ℕ → ℤ × ℤ) (B : α → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (l : List α) (hne : l ≠ []) (hl : IsCCWEndList (l.map fun i => H i 0)) (x y : ℤ × ℤ) :
    ∃ a ∈ l, ∃ b ∈ l,
      (((l.zip (l.rotate 1)).map fun p => |B p.2 x y - B p.1 x y|).sum) ≤
        2 * |B b x y - B a x y| := by
  have hn : 0 < l.length := List.length_pos_iff.mpr hne
  have hex : (Finset.univ : Finset (Fin l.length)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i : Fin l.length => B (l.get i) x y) hex
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun i : Fin l.length => B (l.get i) x y) hex
  refine ⟨l.get a, List.get_mem _ _, l.get b, List.get_mem _ _, ?_⟩
  have hg : ∀ i : Fin l.length, H (l.get i) 0 ∈ rays ω (H (l.get i) 0 0) := by
    intro i
    rw [(hH (l.get i)).apply_zero 0]
    exact (hH (l.get i)).mem_rays 0
  have hc : ∀ i j k : Fin l.length, i < j → j < k →
      EndsCCW (H (l.get i) 0) (H (l.get j) 0) (H (l.get k) 0) := by
    intro i j k hij hjk
    simpa using hl.endsCCW (i := i.val) (j := j.val) (k := k.val) hij hjk (by simp)
  have hno := classVariation_no_alternation hω (fun i => H (l.get i) 0)
    (fun i => B (l.get i)) hg (fun i => hB (l.get i)) hc x y
  have hab : B (l.get a) x y ≤ B (l.get b) x y := ha b (Finset.mem_univ _)
  rw [Faces.variationAux_zip_rotate_sum l (fun a b => |B b x y - B a x y|),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  exact PartA.sum_abs_finRotate_le_two_mul_range hno hab
    (fun i => ha i (Finset.mem_univ _)) (fun i => hb i (Finset.mem_univ _))

end AhlbergHoffman.A2.EndBoundary
