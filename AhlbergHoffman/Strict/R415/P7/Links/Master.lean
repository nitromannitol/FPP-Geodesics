/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.Clipping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The capped master comparison

Link-list entries are normalized signed
costs X/β. The input inequalities are exactly the unclipped regular-piece
comparison and the tunnel bound for every retained piece. The list keeps
links in exceptional regular pieces; only M enters their loss coefficient.
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.P7

def tailCharge (T x : ℝ) : ℝ := if T < x then x else 0

theorem tailCharge_nonneg {x : ℝ} (hx : 0 ≤ x) (T : ℝ) : 0 ≤ tailCharge T x := by
  unfold tailCharge
  split <;> first | exact hx | exact le_rfl

theorem le_threshold_add_tail {T x : ℝ} (hT : 0 ≤ T) : x ≤ T+tailCharge T x := by
  unfold tailCharge
  split_ifs with hx <;> linarith

theorem sum_clip_le_upper {J M : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (xs : List ℝ) :
    (xs.map (clip J M)).sum ≤ (xs.length : ℝ)*M := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [clip_le_upper_cap hJ hM x,ih]

theorem sum_clip_le_sum {J M : ℝ} (xs : List ℝ) (hx : ∀ x ∈ xs, -J ≤ x) :
    (xs.map (clip J M)).sum ≤ xs.sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (clip_le_of_lower_bound (hx x (by simp)))
      (ih (fun y hy => hx y (by simp only [List.mem_cons]; exact Or.inr hy)))

def exceptionalPieces {ι : Type*} [Fintype ι] (regular : Set ι) (links : ι → List ℝ) (J : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => i ∉ regular ∨ ∃ x ∈ links i, x < -J)

theorem capped_master_comparison {ι : Type*} [Fintype ι]
    (regular : Set ι) (links : ι → List ℝ) (cost Y E : ι → ℝ)
    {J M T : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (hT : 0 ≤ T) (q : ℕ)
    (hlength : ∀ i, (links i).length ≤ q)
    (hregular : ∀ i, i ∈ regular → (links i).sum ≤ cost i)
    (htunnel : ∀ i, -(Y i+E i) ≤ cost i)
    (hY : ∀ i, 0 ≤ Y i) (hE : ∀ i, 0 ≤ E i) :
    (∑ i, (links i |>.map (clip J M)).sum)-
        ((q : ℝ)*M+2*T)*(exceptionalPieces regular links J).card-
        ∑ i, (tailCharge T (Y i)+tailCharge T (E i)) ≤ ∑ i, cost i := by
  let bad := exceptionalPieces regular links J
  let A := (q : ℝ)*M+2*T
  have hpiece (i : ι) :
      (links i |>.map (clip J M)).sum-(if i ∈ bad then A else 0)-
        (tailCharge T (Y i)+tailCharge T (E i)) ≤ cost i := by
    by_cases hi : i ∈ bad
    · rw [ite_eq_left hi]
      have hcap := (sum_clip_le_upper hJ hM (links i)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hlength i : ((links i).length : ℝ) ≤ (q : ℝ)) hM)
      have hsplit := add_le_add (le_threshold_add_tail (x := Y i) hT)
        (le_threshold_add_tail (x := E i) hT)
      dsimp only [A]
      linarith only [hcap,hsplit,htunnel i]
    · rw [ite_eq_right hi]
      have hgood : i ∈ regular ∧ ∀ x ∈ links i, -J ≤ x := by
        have hb : ¬ (i ∉ regular ∨ ∃ x ∈ links i, x < -J) := by
          simpa only [bad,exceptionalPieces,Finset.mem_filter,Finset.mem_univ,true_and] using hi
        push Not at hb
        exact hb
      have hraw := (sum_clip_le_sum (M := M) (links i) hgood.2).trans (hregular i hgood.1)
      linarith only [hraw,tailCharge_nonneg (hY i) T,tailCharge_nonneg (hE i) T]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpiece i)
  have hbad : (∑ i, if i ∈ bad then A else 0) = A*(bad.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hbad] at hsum
  exact hsum

end AhlbergHoffman.Strict.R415.P7
