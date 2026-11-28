/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # From the circular variation estimate to variation on an ordered set of rays -/

@[expose] public section

open Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Removing the closing edge of a cyclic list only decreases its variation. -/
theorem sum_abs_sub_le_of_finiteCyclicVariation {ω : Config}
    (hvariation : FiniteCyclicVariation ω) {n : ℕ}
    {g : Fin (n + 1) → Ray} (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hccw : ∀ i j k : Fin (n + 1), i < j → j < k → EndsCCW (g i) (g j) (g k))
    {B : Fin (n + 1) → Cocycle} (hB : ∀ i, IsBusemann ω (g i) (B i))
    (x y : Vertex) :
    ∑ i : Fin n, |B i.succ x y - B i.castSucc x y| ≤
      4 * (passageTime ω x y : ℝ) := by
  have hc := hvariation hg hccw hB x y
  have heq : (∑ i : Fin (n + 1), |B (finRotate (n + 1) i) x y - B i x y|) =
      (∑ i : Fin n, |B i.succ x y - B i.castSucc x y|) +
        |B 0 x y - B (Fin.last n) x y| := by
    rw [Fin.sum_univ_castSucc, finRotate_last]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hr : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [hr]
  rw [heq] at hc
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hc

/-- The supremum over finite strictly ordered chains retains the coordinate bound of the circular
variation estimate. -/
theorem eVariationOn_le_of_finiteCyclicVariation {α : Type*} [LinearOrder α]
    {ω : Config} (hvariation : FiniteCyclicVariation ω)
    {s : Set α} {g : α → Ray} (hg : ∀ a ∈ s, g a ∈ rays ω (g a 0))
    (hccw : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → EndsCCW (g a) (g b) (g c))
    {B : α → Cocycle} (hB : ∀ a ∈ s, IsBusemann ω (g a) (B a)) (x y : Vertex) :
    eVariationOn (fun a => B a x y) s ≤ ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  apply iSup_le
  rintro ⟨n, u, hum, hus⟩
  let f : Fin (n + 1) → Ray := fun i => g (u i)
  let C : Fin (n + 1) → Cocycle := fun i => B (u i)
  have hi (i : Fin (n + 1)) : (i : ℕ) ∈ Set.Iic n := by
    exact Nat.le_of_lt_succ i.isLt
  have hf : ∀ i, f i ∈ rays ω (f i 0) := fun i => hg _ (hus _ (hi i))
  have hC : ∀ i, IsBusemann ω (f i) (C i) := fun i => hB _ (hus _ (hi i))
  have hc : ∀ i j k : Fin (n + 1), i < j → j < k → EndsCCW (f i) (f j) (f k) := by
    intro i j k hij hjk
    exact hccw _ (hus _ (hi i)) _ (hus _ (hi j)) _ (hus _ (hi k))
      (hum (hi i) (hi j) hij) (hum (hi j) (hi k) hjk)
  have hreal := sum_abs_sub_le_of_finiteCyclicVariation hvariation hf hc hC x y
  have hsum : (∑ i : Fin n, |C i.succ x y - C i.castSucc x y|) =
      ∑ i ∈ Finset.range n, |B (u (i + 1)) x y - B (u i) x y| := by
    simp only [C, Fin.val_succ, Fin.val_castSucc]
    exact Fin.sum_univ_eq_sum_range (fun i => |B (u (i + 1)) x y - B (u i) x y|) n
  rw [hsum] at hreal
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

end AhlbergHoffman.A2.PartB.CornerFlux
