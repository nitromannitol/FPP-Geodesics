/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.AncestryAux

/-!
# Tight successors on the infinite-ancestry set

If every edge of the infinite-ancestry set is tight for a coalescing family's cocycle, the unique
tight-successor property places arbitrarily long backward chains in that family. Its finite ancestry
then makes the infinite-ancestry set empty. This is a pathwise statement.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem finite_ancestors_of_tight_on_infinite_ancestry {ω : Config} (hω : IsMetricConfig ω)
    {d : ℤ × ℤ → ℤ × ℤ} (hgeo : ∀ x, arrowPath d x ∈ rays ω x)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ x, H x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (H x) (H y))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    (hfinite : ∀ y, (ancestors H y).Finite)
    (htight : ∀ x, (ancestors (arrowPath d) x).Infinite →
      IsTightSuccessor ω B x (x + d x)) :
    ∀ y, (ancestors (arrowPath d) y).Finite := by
  classical
  obtain ⟨-, htail, htightH⟩ := coalescing_family_busemann hω hH hcoal hB
  let I := R418.Back.infAnc (fun x => x + d x)
  have hpred (y : I) : ∃ x, x ∈ I ∧ x + d x = y := by
    obtain ⟨x, hx, hxI⟩ := R418.Back.exists_pred_mem_infAnc
      (finite_arrowPredecessors_of_rays hgeo y) y.property
    exact ⟨x, hxI, hx⟩
  let pred : I → I := fun y => ⟨Classical.choose (hpred y),
    (Classical.choose_spec (hpred y)).1⟩
  have hpred_next (y : I) : (pred y : ℤ × ℤ) + d (pred y) = y :=
    (Classical.choose_spec (hpred y)).2
  have hnext (x : I) : (x : ℤ × ℤ) + d x = H x 1 := by
    apply (htightH x _).mp
    apply htight
    simpa only [ancestors_arrowPath_eq_anc, I, R418.Back.infAnc, Set.mem_ofPred_eq]
      using x.property
  intro y
  by_contra hy
  have hyI : y ∈ I := by
    simpa only [ancestors_arrowPath_eq_anc, I, R418.Back.infAnc, Set.mem_ofPred_eq,
      Set.Infinite] using hy
  let p : ℕ → I := fun n => pred^[n] ⟨y, hyI⟩
  have hpstep (n : ℕ) : H (p (n + 1)) 1 = p n := by
    rw [← hnext]
    simpa only [p, Function.iterate_succ_apply'] using hpred_next (p n)
  have hp (n : ℕ) : H (p n) n = y := by
    induction n with
    | zero => exact (hH y).1
    | succ n ih =>
        calc
          H (p (n + 1)) (n + 1) = H (p (n + 1)) (1 + n) := by
            congr 1
            omega
          _ = H (H (p (n + 1)) 1) n := (htail (p (n + 1)) 1 n).symm
          _ = y := by rw [hpstep]; exact ih
  have hinj : Function.Injective (fun n => (p n : ℤ × ℤ)) := by
    intro n m hnm
    dsimp only at hnm
    have hm := hp m
    rw [← hnm] at hm
    exact R418.isRay_injective_of_pos hω.1 (hH (p n)).2 ((hp n).trans hm.symm)
  apply (Set.infinite_range_of_injective hinj).not_finite
  apply (hfinite y).subset
  rintro x ⟨n, rfl⟩
  exact ⟨n, hp n⟩

end AhlbergHoffman.A2.PartA
