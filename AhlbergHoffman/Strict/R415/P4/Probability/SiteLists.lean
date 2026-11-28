/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Tactic

/-! # Initial distance and successive distances of finite planar site lists -/

@[expose] public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

abbrev GridSite := Fin 2 → ℤ

def gridNorm (z : GridSite) : ℕ := ∑ i, (z i).natAbs

def siteIncrements (start : GridSite) : List GridSite → List GridSite
  | [] => []
  | z :: l => (z - start) :: siteIncrements z l

def siteVisitLength (start : GridSite) (l : List GridSite) : ℕ :=
  ((siteIncrements start l).map gridNorm).sum

theorem siteIncrements_length (start : GridSite) (l : List GridSite) :
    (siteIncrements start l).length = l.length := by
  induction l generalizing start with
  | nil => rfl
  | cons z l ih => simp only [siteIncrements, List.length_cons, ih]

theorem siteVisitLength_nil (start : GridSite) : siteVisitLength start [] = 0 := rfl

theorem siteVisitLength_cons (start z : GridSite) (l : List GridSite) :
    siteVisitLength start (z :: l) = gridNorm (z - start) + siteVisitLength z l := rfl

theorem gridNorm_triangle (a b c : GridSite) :
    gridNorm (c - a) ≤ gridNorm (b - a) + gridNorm (c - b) := by
  rw [gridNorm, gridNorm, gridNorm, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change (c i - a i).natAbs ≤ (b i - a i).natAbs + (c i - b i).natAbs
  have heq : c i - a i = (b i - a i) + (c i - b i) := by omega
  rw [heq]
  exact Int.natAbs_add_le _ _

theorem gridNorm_pos {a b : GridSite} (hab : a ≠ b) : 0 < gridNorm (b - a) := by
  apply Nat.pos_of_ne_zero
  intro hz
  apply hab
  funext i
  have hi : ((b - a) i).natAbs ≤ gridNorm (b - a) := by
    dsimp only [gridNorm]
    exact Finset.single_le_sum (f := fun j : Fin 2 => ((b - a) j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [hz] at hi
  exact (sub_eq_zero.1 (Int.natAbs_eq_zero.1 (Nat.eq_zero_of_le_zero hi))).symm

theorem siteVisitLength_triangle (start mid : GridSite) (l : List GridSite) :
    siteVisitLength start l ≤ gridNorm (mid - start) + siteVisitLength mid l := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons z l =>
    simp only [siteVisitLength_cons]
    have h := gridNorm_triangle start mid z
    omega

theorem siteVisitLength_sublist {l l' : List GridSite} (h : List.Sublist l l') (start : GridSite) :
    siteVisitLength start l ≤ siteVisitLength start l' := by
  induction h generalizing start with
  | slnil => exact le_rfl
  | cons z h ih =>
    rw [siteVisitLength_cons]
    exact (siteVisitLength_triangle start z _).trans (Nat.add_le_add_left (ih z) _)
  | cons_cons z h ih =>
    simp only [siteVisitLength_cons]
    exact Nat.add_le_add_left (ih z) _

theorem list_length_le_visitLength_of_not_mem {l : List GridSite} (hl : l.Nodup)
    (start : GridSite) (hs : start ∉ l) : l.length ≤ siteVisitLength start l := by
  induction l generalizing start with
  | nil => exact le_rfl
  | cons z l ih =>
    have hnd := List.nodup_cons.1 hl
    have hne : start ≠ z := fun heq => hs (List.mem_cons.2 (Or.inl heq))
    have hp := gridNorm_pos hne
    have ht := ih hnd.2 z hnd.1
    rw [List.length_cons, siteVisitLength_cons]
    omega

theorem list_length_le_visitLength_add_one {l : List GridSite} (hl : l.Nodup)
    (start : GridSite) : l.length ≤ siteVisitLength start l + 1 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons z l =>
    have hn := List.nodup_cons.1 hl
    have ht := list_length_le_visitLength_of_not_mem hn.2 z hn.1
    rw [List.length_cons, siteVisitLength_cons]
    omega

theorem siteIncrements_injective (start : GridSite) : Function.Injective (siteIncrements start) := by
  intro l l' heq
  induction l generalizing start l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons w l' => cases heq
  | cons z l ih =>
    cases l' with
    | nil => cases heq
    | cons w l' =>
      have hp := List.cons.inj heq
      have hzw : z = w := by
        have h := congrArg (fun v : GridSite => v + start) hp.1
        simpa only [sub_add_cancel] using h
      subst w
      exact congrArg (List.cons z) (ih z hp.2)

end AhlbergHoffman.Strict.R415.P4
