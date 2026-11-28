/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder.Boundary

/-! # Disjoint paths preserve circular order across a square annulus -/

@[expose] public section

open SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

theorem exists_cycle_of_annulus {a b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hab : ∀ i j, a i ≠ b j) {r R s S : ℤ} (hr : 0 < r) (hrR : r < R)
    {L LA ta tb : ℕ} (hL : 0 < L) (hL8 : (L : ℤ) < 8 * r)
    (hLA : 0 < LA) (hLA8 : (LA : ℤ) < 8 * R)
    (ha0 : a 0 = sqPt r s) (hb0 : b 0 = sqPt r (s + L))
    (haout : ∀ i, 0 < i → ¬ InClosedBox r (a i))
    (hbout : ∀ i, 0 < i → ¬ InClosedBox r (b i))
    (hain : ∀ i < ta, InBox R (a i)) (hbin : ∀ i < tb, InBox R (b i))
    (hta : 0 < ta) (htb : 0 < tb)
    (haL : a ta = sqPt R (S + LA)) (hbL : b tb = sqPt R S) :
    ∃ P : squareLattice.Walk (a 0) (a 0), P.IsCycle ∧
      (∀ j < L, (sqPt r (s + j), sqPt r (s + j + 1)) ∈ P.darts.map (·.toProd)) ∧
      (∀ j < LA, (sqPt R (S + j), sqPt R (S + j + 1)) ∈ P.darts.map (·.toProd)) ∧
      (∀ z ∈ P.support, z ∈ Set.range a ∨ z ∈ Set.range b ∨
        InClosedBox r z ∨ ¬ InBox R z) := by
  let B := boundaryThen b r s L
  have hB0 : B 0 = a 0 := by
    dsimp only [B]
    rw [boundaryThen_arc _ _ _ (Nat.zero_le L), Nat.cast_zero, add_zero, ha0]
  have hBL : B (0 + (L + tb)) = sqPt R S := by
    dsimp only [B]
    rw [zero_add, boundaryThen_tail hb0, hbL]
  have haL' : a (0 + ta) = sqPt R (S + LA) := by simpa only [zero_add] using haL
  have hRad : 0 < R := hr.trans hrR
  have hBadj := boundaryThen_adj hb.adj hr hb0
  have hBin := boundaryThen_inBox (s := s) (L := L) hr hrR hbin
  have hBinj := boundaryThen_injective (s := s) hb.injective hr hL8 hbout
  have hAB := boundaryThen_intersection hr hL8 ha0 haout hab
  let F := polyFn a B R S 0 (L + tb) LA ta
  have hFadj := polyFn_adj ha.adj hBadj hRad hBL haL' hLA hta
  have hFinj := polyFn_injOn hRad hBL haL' hLA hLA8
    (fun i hi => hBin i (by omega)) (fun i hi => hain i (by omega)) hBinj ha.injective hAB
  have hF0 : F 0 = a 0 := by
    dsimp only [F]
    rw [polyFn_b (Nat.zero_le _), zero_add, hB0]
  have hFend : F (L + tb + LA + ta) = a 0 := by
    dsimp only [F]
    rw [polyFn_a hLA haL' le_rfl, Nat.sub_self, zero_add]
  have hclose : F (0 + (L + tb + LA + ta)) = F 0 := by rw [zero_add, hFend, hF0]
  let P := ((seqWalk F hFadj 0 (L + tb + LA + ta)).copy rfl hclose).copy hF0 hF0
  have hP : P.IsCycle :=
    (Walk.isCycle_copy _ hF0).2 (isCycle_seqWalk hFadj (by omega) hclose hFinj)
  have hdart : ∀ j < L + tb + LA + ta, (F j, F (j + 1)) ∈ P.darts.map (·.toProd) := by
    intro j hj
    dsimp only [P]
    rw [Walk.darts_copy, Walk.darts_copy, darts_seqWalk]
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, by simp only [zero_add]⟩
  have hinner : ∀ j ≤ L, F j = sqPt r (s + j) := by
    intro j hj
    dsimp only [F]
    rw [polyFn_b (by omega), zero_add]
    exact boundaryThen_arc _ _ _ hj
  have houter : ∀ j ≤ LA, F (L + tb + j) = sqPt R (S + j) :=
    fun j hj => polyFn_arc hBL hj
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro j hj
    have h := hdart j (by omega)
    rw [hinner j hj.le, hinner (j + 1) hj,
      show s + ((j + 1 : ℕ) : ℤ) = s + j + 1 by omega] at h
    exact h
  · intro j hj
    have h := hdart (L + tb + j) (by omega)
    rw [houter j hj.le, show L + tb + j + 1 = L + tb + (j + 1) by omega,
      houter (j + 1) hj, show S + ((j + 1 : ℕ) : ℤ) = S + j + 1 by omega] at h
    exact h
  · intro z hz
    rw [Walk.support_copy, Walk.support_copy, mem_support_seqWalk_iff] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    rw [zero_add]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact Or.inl ⟨0, hF0.symm⟩
    dsimp only [F]
    rcases polyFn_cases (b := B) haL' hLA hi0 hi with ⟨hiB, he⟩ | ⟨-, -, he⟩ | ⟨-, he⟩
    · rw [he, zero_add]
      dsimp only [B]
      by_cases hiL : i ≤ L
      · exact Or.inr (Or.inr (Or.inl (by rw [boundaryThen_arc _ _ _ hiL]; exact (sqPt_mem hr _).1)))
      · exact Or.inr (Or.inl ⟨i - L, by rw [boundaryThen, ite_eq_right hiL]⟩)
    · exact Or.inr (Or.inr (Or.inr (by rw [he]; exact (sqPt_mem hRad _).2)))
    · exact Or.inl ⟨_, he.symm⟩

theorem annulus_not_reverse {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b)
    (hag : ∀ i j, a i ≠ g j) (hgb : ∀ i j, g i ≠ b j) (hab : ∀ i j, a i ≠ b j)
    {r R s S : ℤ} (hr : 0 < r) (hrR : r < R)
    {L lg LA lG ta tg tb : ℕ} (hlg : 0 < lg) (hlgL : lg < L) (hL8 : (L : ℤ) < 8 * r)
    (hlG : 0 < lG) (hlGLA : lG < LA) (hLA8 : (LA : ℤ) < 8 * R)
    (ha0 : a 0 = sqPt r s) (hg0 : g 0 = sqPt r (s + lg)) (hb0 : b 0 = sqPt r (s + L))
    (haout : ∀ i, 0 < i → ¬ InClosedBox r (a i))
    (hgout : ∀ i, 0 < i → ¬ InClosedBox r (g i))
    (hbout : ∀ i, 0 < i → ¬ InClosedBox r (b i))
    (hain : ∀ i < ta, InBox R (a i)) (hgin : ∀ i < tg, InBox R (g i))
    (hbin : ∀ i < tb, InBox R (b i)) (hta : 0 < ta) (htg : 1 < tg) (htb : 0 < tb)
    (haL : a ta = sqPt R (S + LA)) (hgL : g tg = sqPt R (S + lG))
    (hbL : b tb = sqPt R S) : False := by
  obtain ⟨P, hP, hinner, houter, hsupp⟩ := exists_cycle_of_annulus ha hb hab hr hrR
    (by omega) hL8 (by omega) hLA8 ha0 hb0 haout hbout hain hbin hta htb haL hbL
  have hoff : ∀ i, 0 < i → i < tg → g i ∉ P.support := by
    intro i hi hit hmem
    rcases hsupp _ hmem with ⟨j, he⟩ | ⟨j, he⟩ | he | he
    · exact hag j i he
    · exact hgb i j he.symm
    · exact hgout i hi he
    · exact he (hgin i hit)
  obtain ⟨k, -, -, hk⟩ := exists_winding_of_isCycle hP
  have hin1 := hinner (lg - 1) (by omega)
  have hin2 := hinner lg hlgL
  rw [show s + ((lg - 1 : ℕ) : ℤ) = s + lg - 1 by omega,
    show s + lg - 1 + 1 = s + lg by omega] at hin1
  have hadj : squareLattice.Adj (sqPt r (s + lg)) (g 1) := by rw [← hg0]; exact hg.adj 0
  have hleft := ccwSBtw_sqPt_outward hr (s + lg) hadj (hgout 1 (by omega))
  have hwind1 : winding P (g 1) = k := by
    rw [hk _ _ _ _ hin1 hin2 hadj (hoff 1 (by omega) htg), ite_eq_left hleft]
  have hout1 := houter (lG - 1) (by omega)
  have hout2 := houter lG hlGLA
  rw [show S + ((lG - 1 : ℕ) : ℤ) = S + lG - 1 by omega,
    show S + lG - 1 + 1 = S + lG by omega] at hout1
  have hadj' : squareLattice.Adj (sqPt R (S + lG)) (g (tg - 1)) := by
    rw [← hgL]
    have h := hg.adj (tg - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h.symm
  have hright := ccwSBtw_sqPt_inward (hr.trans hrR) (S + lG) hadj' (hgin _ (by omega))
  have hwind2 : winding P (g (tg - 1)) ≠ k :=
    (winding_ne_iff_of_isCycle hP hk hout1 hout2 hadj' (hoff _ (by omega) (by omega))).2 hright
  have heq : winding P (g 1) = winding P (g (tg - 1)) := by
    refine winding_eq_of_walk P
      ((seqWalk g hg.adj 1 (tg - 2)).copy rfl (by congr 1; omega)) ?_
    intro z hz
    rw [Walk.support_copy, mem_support_seqWalk_iff] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    exact hoff _ (by omega) (by omega)
  exact hwind2 (heq.symm.trans hwind1)

end AhlbergHoffman.A2.PartC
