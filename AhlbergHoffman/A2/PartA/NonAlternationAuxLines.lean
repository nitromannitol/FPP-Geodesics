/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.NonAlternationAuxPaths

/-!
# A simple line joining two rays in a connected vertex set
-/

@[expose] public section

open Filter Set SimpleGraph

namespace AhlbergHoffman.A2.PartA

open Planar

theorem exists_line_in_of_connected_rays {S : Set (ℤ × ℤ)}
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∃ p : squareLattice.Walk u v, ∀ z ∈ p.support, z ∈ S)
    {g h : ℕ → ℤ × ℤ} (hg : Planar.IsRay squareLattice g) (hh : Planar.IsRay squareLattice h)
    (hfin : (range g ∩ range h).Finite)
    (hgS : ∀ᶠ n in atTop, g n ∈ S) (hhS : ∀ᶠ n in atTop, h n ∈ S) :
    ∃ ℓ : ℤ → ℤ × ℤ, IsLine squareLattice ℓ ∧ (∀ n, ℓ n ∈ S) ∧
      Coalesce (fun n : ℕ => ℓ (-(n : ℤ))) g ∧ Coalesce (fun n : ℕ => ℓ (n : ℤ)) h := by
  have hout := hg.tendsto_cofinite hfin.compl_mem_cofinite
  obtain ⟨K, hK⟩ := (hgS.and hout).exists_forall_of_atTop
  obtain ⟨L, hL⟩ := hhS.exists_forall_of_atTop
  let a : ℕ → ℤ × ℤ := fun n => g (K + n)
  let b : ℕ → ℤ × ℤ := fun n => h (L + n)
  have ha : Planar.IsRay squareLattice a := by
    refine ⟨fun n => ?_, fun i j he => ?_⟩
    · exact hg.adj (K + n)
    · have := hg.injective he
      omega
  have hb : Planar.IsRay squareLattice b := by
    refine ⟨fun n => ?_, fun i j he => ?_⟩
    · exact hh.adj (L + n)
    · have := hh.injective he
      omega
  have haS : ∀ n, a n ∈ S := fun n => (hK (K + n) (by omega)).1
  have hbS : ∀ n, b n ∈ S := fun n => hL (L + n) (by omega)
  have hab : ∀ m n, a m ≠ b n := by
    intro m n he
    exact (hK (K + m) (by omega)).2 ⟨⟨K + m, rfl⟩, ⟨L + n, he.symm⟩⟩
  obtain ⟨q, hq⟩ := hS (a 0) (haS 0) (b 0) (hbS 0)
  obtain ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, p, hp, hpS, hpA, hpB⟩ :=
    exists_path_between_sets (A := range a) (B := range b)
      ⟨a 0, ⟨0, rfl⟩, b 0, ⟨0, rfl⟩, q, hq⟩
  refine ⟨lineThroughPath p, isLine_lineThroughPath ha hb hab hp hpA hpB, ?_, ?_, ?_⟩
  · intro n
    rw [lineThroughPath]
    split_ifs
    · exact haS _
    · exact hpS _ (p.getVert_mem_support _)
    · exact hbS _
  · refine ⟨0, K + i, fun n => ?_⟩
    simp only [zero_add, lineThroughPath_neg]
    change g (K + (i + n)) = g (K + i + n)
    rw [Nat.add_assoc]
  · refine ⟨p.length, L + j, fun n => ?_⟩
    simp only [Nat.cast_add, lineThroughPath_pos]
    change h (L + (j + n)) = h (L + j + n)
    rw [Nat.add_assoc]

theorem isRay_line_pos {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ) (a : ℤ) :
    Planar.IsRay squareLattice (fun n : ℕ => ℓ (a + n)) := by
  refine ⟨fun n => ?_, fun i j he => ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hℓ.adj (a + n)
  · have := hℓ.injective he
    omega

theorem isRay_line_neg {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ) (a : ℤ) :
    Planar.IsRay squareLattice (fun n : ℕ => ℓ (a - n)) := by
  refine ⟨fun n => ?_, fun i j he => ?_⟩
  · have h := (hℓ.adj (a - ((n + 1 : ℕ) : ℤ))).symm
    rwa [show a - ((n + 1 : ℕ) : ℤ) + 1 = a - n by omega] at h
  · have := hℓ.injective he
    omega

theorem coalesce_line_pos (ℓ : ℤ → ℤ × ℤ) (a : ℤ) :
    Coalesce (fun n : ℕ => ℓ (a + n)) (fun n : ℕ => ℓ (n : ℤ)) := by
  refine ⟨a.natAbs, (a + a.natAbs).toNat, fun n => ?_⟩
  apply congrArg ℓ
  push_cast
  have ha := neg_abs_le a
  omega

theorem coalesce_line_neg (ℓ : ℤ → ℤ × ℤ) (a : ℤ) :
    Coalesce (fun n : ℕ => ℓ (a - n)) (fun n : ℕ => ℓ (-(n : ℤ))) := by
  refine ⟨a.natAbs, ((a.natAbs : ℤ) - a).toNat, fun n => ?_⟩
  apply congrArg ℓ
  push_cast
  have ha := le_abs_self a
  omega

theorem line_rays_meet_only_zero {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (a : ℤ) {i j : ℕ} (he : ℓ (a - i) = ℓ (a + j)) : i = 0 ∧ j = 0 := by
  have := hℓ.injective he
  omega

theorem treeLike_of_meet_only_zero {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0)
    (h : ∀ i j, a i = b j → i = 0 ∧ j = 0) : TreeLike a b := by
  intro i j he
  obtain ⟨rfl, rfl⟩ := h i j he
  exact ⟨rfl, fun k hk => by rw [Nat.le_zero.mp hk]; exact h0⟩

theorem meet_prependRay_only_zero {u v : ℤ × ℤ} {p : squareLattice.Walk u v}
    {a g : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a) (ha0 : a 0 = u)
    (hpre : ∀ k, k ≤ p.length → p.getVert k ∈ range a → k = 0)
    (hdisj : ∀ i j, a i ≠ g j) {i j : ℕ} (he : a i = prependRay p g j) :
    i = 0 ∧ j = 0 := by
  by_cases hj : j ≤ p.length
  · rw [prependRay_prefix p g hj] at he
    have hj0 := hpre j hj ⟨i, he⟩
    subst j
    rw [Walk.getVert_zero, ← ha0] at he
    exact ⟨ha.injective he, rfl⟩
  · rw [prependRay, ite_eq_right hj] at he
    exact False.elim (hdisj _ _ he)

end AhlbergHoffman.A2.PartA
