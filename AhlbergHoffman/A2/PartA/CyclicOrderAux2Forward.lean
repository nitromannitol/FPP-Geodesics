/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Selected

/-!
# Circular order of forward rays with arbitrary roots
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartA

open Planar

theorem exists_rooted_tree_of_finite_intersections {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hc : Planar.IsRay squareLattice c)
    (hab : (range a ∩ range b).Finite) (hbc : (range b ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite) :
    ∃ f g h : ℕ → ℤ × ℤ, Planar.IsRay squareLattice f ∧ Planar.IsRay squareLattice g ∧
      Planar.IsRay squareLattice h ∧ g 0 = f 0 ∧ h 0 = f 0 ∧
      TreeLike f g ∧ TreeLike g h ∧ TreeLike f h ∧
      f ≠ g ∧ g ≠ h ∧ f ≠ h ∧ Coalesce f a ∧ Coalesce g b ∧ Coalesce h c := by
  obtain ⟨B, hB⟩ := exists_box_bound_of_finite ((hab.union hbc).union hac)
  let N := B + (max |(a 0).1| |(a 0).2|).toNat +
    (max |(b 0).1| |(b 0).2|).toNat + (max |(c 0).1| |(c 0).2|).toNat + 1
  have hN : 0 < N := by dsimp only [N]; omega
  have hBN : B ≤ N := by dsimp only [N]; omega
  have hroot (g : ℕ → ℤ × ℤ) (hroot : (max |(g 0).1| |(g 0).2|).toNat ≤ N) :
      max |(g 0).1| |(g 0).2| ≤ (N : ℤ) := by
    have := Int.self_le_toNat (max |(g 0).1| |(g 0).2|)
    omega
  obtain ⟨i, hi⟩ := exists_isLastVisit_of_injective ha.injective (hroot a (by dsimp only [N]; omega))
  obtain ⟨j, hj⟩ := exists_isLastVisit_of_injective hb.injective (hroot b (by dsimp only [N]; omega))
  obtain ⟨k, hk⟩ := exists_isLastVisit_of_injective hc.injective (hroot c (by dsimp only [N]; omega))
  have hab' := disjoint_tails_of_box_containing_intersection (l := j) ha
    (fun z hz => hB z (Or.inl (Or.inl hz))) hBN hi
  have hbc' := disjoint_tails_of_box_containing_intersection (l := k) hb
    (fun z hz => hB z (Or.inl (Or.inr hz))) hBN hj
  have hac' := disjoint_tails_of_box_containing_intersection (l := k) ha
    (fun z hz => hB z (Or.inr hz)) hBN hi
  obtain ⟨f, g, h, hf, hg, hh, hg0, hh0, hfg, hgh, hfh,
    hnefg, hnegh, hnefh, hfa, hgb, hhc, _⟩ :=
    exists_rooted_tree_of_lastVisits ha hb hc hN hi hj hk hab' hbc' hac'
  exact ⟨f, g, h, hf, hg, hh, hg0, hh0, hfg, hgh, hfh, hnefg, hnegh, hnefh, hfa, hgb, hhc⟩

theorem tendsto_fst_of_coalesce {a b : ℕ → ℤ × ℤ} (hc : Coalesce a b)
    (hb : Tendsto (fun n => (b n).1) atTop atTop) :
    Tendsto (fun n => (a n).1) atTop atTop := by
  obtain ⟨i, j, hij⟩ := hc
  apply (tendsto_add_atTop_iff_nat (f := fun n => (a n).1) i).mp
  have h := hb.comp (tendsto_add_atTop_nat j)
  apply h.congr'
  filter_upwards [] with n
  exact congrArg Prod.fst (by simpa only [Nat.add_comm] using (hij n).symm)

theorem endsCCW_iff_cyclic_eventuallyBelow_of_finite_intersections {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hc : Planar.IsRay squareLattice c)
    (hab : (range a ∩ range b).Finite) (hbc : (range b ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite)
    (hfa : Tendsto (fun n => (a n).1) atTop atTop)
    (hfb : Tendsto (fun n => (b n).1) atTop atTop)
    (hfc : Tendsto (fun n => (c n).1) atTop atTop) :
    EndsCCW a b c ↔
      (EventuallyBelow a b ∧ EventuallyBelow b c ∨
       EventuallyBelow b c ∧ EventuallyBelow c a ∨
       EventuallyBelow c a ∧ EventuallyBelow a b) := by
  obtain ⟨f, g, h, hf, hg, hh, hg0, hh0, hfg, hgh, hfh,
    hnefg, hnegh, hnefh, hca, hcb, hcc⟩ :=
    exists_rooted_tree_of_finite_intersections ha hb hc hab hbc hac
  have hff := tendsto_fst_of_coalesce hca hfa
  have hgf := tendsto_fst_of_coalesce hcb hfb
  have hhf := tendsto_fst_of_coalesce hcc hfc
  have he : EndsCCW f g h ↔ EndsCCW a b c :=
    ⟨endsCCW_of_coalesce hf hg hh ha hb hc hca hcb hcc,
      endsCCW_of_coalesce ha hb hc hf hg hh (coalesce_symmetric hca)
        (coalesce_symmetric hcb) (coalesce_symmetric hcc)⟩
  rw [← he, endsCCW_iff_cyclic_eventuallyBelow hf hg hh hg0 hh0 hfg hgh hfh
    hnefh hnefg hnegh hff hgf hhf]
  have hfg' : EventuallyBelow f g ↔ EventuallyBelow a b :=
    (eventuallyBelow_congr_left hf.adj hff hca).trans (eventuallyBelow_congr_right hg.adj hgf hcb)
  have hgh' : EventuallyBelow g h ↔ EventuallyBelow b c :=
    (eventuallyBelow_congr_left hg.adj hgf hcb).trans (eventuallyBelow_congr_right hh.adj hhf hcc)
  have hhf' : EventuallyBelow h f ↔ EventuallyBelow c a :=
    (eventuallyBelow_congr_left hh.adj hhf hcc).trans (eventuallyBelow_congr_right hf.adj hff hca)
  rw [hfg', hgh', hhf']

end AhlbergHoffman.A2.PartA
