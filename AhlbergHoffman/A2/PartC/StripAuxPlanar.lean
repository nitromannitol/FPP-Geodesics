/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.Infra.Planar.Winding
import Mathlib.Tactic.Linarith

/-!
# Winding calculations for a finite path in a strip

Close the path by horizontal outward segments and a detour below a box containing all the
paths under consideration. No simplicity of this closed walk is required.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open SimpleGraph Planar

/-- Close a finite path by an outward horizontal detour and the bottom of a containing box. -/
def stripClosure {a b : ℤ × ℤ} (p : squareLattice.Walk a b) (L R B : ℤ) :
    squareLattice.Walk a a :=
  p.append ((hWalk b.2 b.1 R).append ((vWalk R b.2 B).append
    ((hWalk B R L).append ((vWalk L B a.2).append (hWalk a.2 L a.1)))))

theorem stripClosure_support {a b z : ℤ × ℤ} {p : squareLattice.Walk a b}
    {L R B : ℤ} (hL : L ≤ a.1) (hR : b.1 ≤ R)
    (hz : z ∈ (stripClosure p L R B).support) :
    z ∈ p.support ∨ (z.2 = b.2 ∧ b.1 ≤ z.1) ∨ z.1 = R ∨ z.2 = B ∨
      z.1 = L ∨ (z.2 = a.2 ∧ z.1 ≤ a.1) := by
  simp only [stripClosure, Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz | hz | hz | hz | hz
  · exact Or.inl hz
  · have h := mem_support_hWalk hz
    exact Or.inr (Or.inl ⟨h.1, by rcases h.2 with h | h <;> omega⟩)
  · exact Or.inr (Or.inr (Or.inl (mem_support_vWalk hz).1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_support_hWalk hz).1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_support_vWalk hz).1))))
  · have h := mem_support_hWalk hz
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h.1, by rcases h.2 with h | h <;> omega⟩))))

theorem strip_crossSum_hWalk {y x₁ x₂ : ℤ} {z : ℤ × ℤ}
    (h₁ : x₁ ≤ z.1) (h₂ : z.1 + 1 ≤ x₂) :
    crossSum (hWalk y x₁ x₂) z = if z.2 < y then -1 else 0 := by
  split_ifs with h
  · rw [crossSum_eq_colRight_sub _ (fun x hx => by
      rw [(mem_support_hWalk hx).1]
      exact h)]
    simp only [colRight]
    rw [ite_eq_right (by omega), ite_eq_left h₂]
    rfl
  · exact crossSum_hWalk_of_le _ _ _ (by omega)

theorem stripClosure_winding_left {a b : ℤ × ℤ} (p : squareLattice.Walk a b)
    {L R B t : ℤ} (hP : ∀ x ∈ p.support, L + 1 < x.1)
    (hR : b.1 ≤ R) (hB : B ≤ t) :
    winding (stripClosure p L R B) (L + 1, t) = if t < a.2 then -1 else 0 := by
  have ha := hP a (Walk.start_mem_support p)
  have hb := hP b (Walk.end_mem_support p)
  have hzero : crossSum p (L + 1, t) = 0 :=
    crossSum_eq_zero_of_support p (Or.inl fun x hx => by have := hP x hx; omega)
  have hbzero : crossSum (hWalk b.2 b.1 R) (L + 1, t) = 0 := by
    apply crossSum_eq_zero_of_support
    left
    intro x hx
    have := mem_support_hWalk hx
    rcases this.2 with h | h <;> omega
  rw [winding_eq_crossSum]
  simp only [stripClosure, crossSum_append, crossSum_vWalk, hzero, hbzero,
    crossSum_hWalk_of_le B R L (z := (L + 1, t)) hB, zero_add]
  exact strip_crossSum_hWalk (z := (L + 1, t)) (by omega) (by omega)

theorem stripClosure_winding_right {a b : ℤ × ℤ} (p : squareLattice.Walk a b)
    {L R B t : ℤ} (hP : ∀ x ∈ p.support, x.1 < R - 1)
    (hL : L ≤ a.1) (hB : B ≤ t) :
    winding (stripClosure p L R B) (R - 1, t) = if t < b.2 then -1 else 0 := by
  have ha := hP a (Walk.start_mem_support p)
  have hb := hP b (Walk.end_mem_support p)
  have hzero : crossSum p (R - 1, t) = 0 :=
    crossSum_eq_zero_of_support p (Or.inl fun x hx => by have := hP x hx; omega)
  have hazero : crossSum (hWalk a.2 L a.1) (R - 1, t) = 0 := by
    apply crossSum_eq_zero_of_support
    left
    intro x hx
    have := mem_support_hWalk hx
    rcases this.2 with h | h <;> omega
  rw [winding_eq_crossSum]
  simp only [stripClosure, crossSum_append, crossSum_vWalk, hzero, hazero,
    crossSum_hWalk_of_le B R L (z := (R - 1, t)) hB, zero_add, add_zero]
  exact strip_crossSum_hWalk (z := (R - 1, t)) (by omega) (by omega)

/-- Inside the containing box, the exterior detour contains no additional strip vertex. -/
theorem stripClosure_notMem {ξ a b z : ℤ × ℤ} {p : squareLattice.Walk a b}
    {L R B : ℤ} (hξ : 0 < ξ.1) (hL : L ≤ a.1) (hR : b.1 ≤ R)
    (hzL : L < z.1) (hzR : z.1 < R) (hzB : B < z.2)
    (hz : z ∈ strip ξ a b) (hzp : z ∉ p.support) :
    z ∉ (stripClosure p L R B).support := by
  intro hc
  rcases stripClosure_support hL hR hc with hp | h | h | h | h | h
  · exact hzp hp
  · have hz' := hz.2
    dsimp [dotZ] at hz'
    rw [h.1] at hz'
    have he : z.1 = b.1 := by nlinarith [h.2]
    have he' : z = b := Prod.ext he h.1
    exact hzp (he' ▸ Walk.end_mem_support p)
  · omega
  · omega
  · omega
  · have hz' := hz.1
    dsimp [dotZ] at hz'
    rw [h.1] at hz'
    have he : z.1 = a.1 := by nlinarith [h.2]
    have he' : z = a := Prod.ext he h.1
    exact hzp (he' ▸ Walk.start_mem_support p)

theorem stripClosure_notMem_low {ξ a b z : ℤ × ℤ} {p : squareLattice.Walk a b}
    {L R B : ℤ} (hξ : 0 < ξ.1) (hab : dotZ ξ a < dotZ ξ b)
    (hL : L ≤ a.1) (hR : b.1 ≤ R)
    (hzL : L < z.1) (hzR : z.1 < R) (hzB : B < z.2)
    (hz : dotZ ξ z ≤ dotZ ξ a) (hza : z.2 ≠ a.2) (hzp : z ∉ p.support) :
    z ∉ (stripClosure p L R B).support := by
  intro hc
  rcases stripClosure_support hL hR hc with hp | h | h | h | h | h
  · exact hzp hp
  · have hz' : dotZ ξ b ≤ dotZ ξ z := by
      dsimp [dotZ]
      rw [h.1]
      nlinarith [h.2]
    exact (not_le_of_gt hab) (hz'.trans hz)
  · omega
  · omega
  · omega
  · exact hza h.1

theorem stripClosure_notMem_high {ξ a b z : ℤ × ℤ} {p : squareLattice.Walk a b}
    {L R B : ℤ} (hξ : 0 < ξ.1) (hab : dotZ ξ a < dotZ ξ b)
    (hL : L ≤ a.1) (hR : b.1 ≤ R)
    (hzL : L < z.1) (hzR : z.1 < R) (hzB : B < z.2)
    (hz : dotZ ξ b ≤ dotZ ξ z) (hzb : z.2 ≠ b.2) (hzp : z ∉ p.support) :
    z ∉ (stripClosure p L R B).support := by
  intro hc
  rcases stripClosure_support hL hR hc with hp | h | h | h | h | h
  · exact hzp hp
  · exact hzb h.1
  · omega
  · omega
  · omega
  · have hz' : dotZ ξ z ≤ dotZ ξ a := by
      dsimp [dotZ]
      rw [h.1]
      nlinarith [h.2]
    exact (not_le_of_gt hab) (hz.trans hz')

/-- At another point on the starting boundary, winding is determined by its height. -/
theorem stripClosure_winding_start {ξ a b q : ℤ × ℤ} (p : squareLattice.Walk a b)
    {L R B : ℤ} (hξ : 0 < ξ.1) (hab : dotZ ξ a < dotZ ξ b)
    (hp : ∀ x ∈ p.support, x ∈ strip ξ a b)
    (hpL : ∀ x ∈ p.support, L + 1 < x.1)
    (hpR : ∀ x ∈ p.support, x.1 < R - 1)
    (hqL : L + 1 < q.1) (hqR : q.1 < R - 1) (hqB : B < q.2)
    (hq : dotZ ξ q = dotZ ξ a) (hqa : q.2 ≠ a.2) (hqp : q ∉ p.support) :
    winding (stripClosure p L R B) q = if q.2 < a.2 then -1 else 0 := by
  have haL := hpL a (Walk.start_mem_support p)
  have hbR := hpR b (Walk.end_mem_support p)
  let r := hWalk q.2 q.1 (L + 1)
  have hr : ∀ x ∈ r.support, x ∉ (stripClosure p L R B).support := by
    intro x hx
    have hxr := mem_support_hWalk hx
    have hxx : L + 1 ≤ x.1 ∧ x.1 ≤ q.1 := by rcases hxr.2 with h | h <;> omega
    have hxlo : dotZ ξ x ≤ dotZ ξ a := by
      rw [← hq]
      dsimp [dotZ]
      rw [hxr.1]
      nlinarith [hxx.2]
    have hxp : x ∉ p.support := by
      intro hxp
      have hh := (hp x hxp).1
      have he : x.1 = q.1 := by
        dsimp [dotZ] at hh hq
        rw [hxr.1] at hh
        nlinarith [hxx.2]
      exact hqp ((Prod.ext he hxr.1) ▸ hxp)
    exact stripClosure_notMem_low hξ hab (by omega) (by omega) (by omega) (by omega)
      (by omega) hxlo (by rw [hxr.1]; exact hqa) hxp
  rw [winding_eq_of_walk (stripClosure p L R B) r hr]
  exact stripClosure_winding_left p hpL (by omega) hqB.le

/-- The analogous winding calculation at the ending boundary. -/
theorem stripClosure_winding_end {ξ a b q : ℤ × ℤ} (p : squareLattice.Walk a b)
    {L R B : ℤ} (hξ : 0 < ξ.1) (hab : dotZ ξ a < dotZ ξ b)
    (hp : ∀ x ∈ p.support, x ∈ strip ξ a b)
    (hpL : ∀ x ∈ p.support, L + 1 < x.1)
    (hpR : ∀ x ∈ p.support, x.1 < R - 1)
    (hqL : L + 1 < q.1) (hqR : q.1 < R - 1) (hqB : B < q.2)
    (hq : dotZ ξ q = dotZ ξ b) (hqb : q.2 ≠ b.2) (hqp : q ∉ p.support) :
    winding (stripClosure p L R B) q = if q.2 < b.2 then -1 else 0 := by
  have haL := hpL a (Walk.start_mem_support p)
  have hbR := hpR b (Walk.end_mem_support p)
  let r := hWalk q.2 q.1 (R - 1)
  have hr : ∀ x ∈ r.support, x ∉ (stripClosure p L R B).support := by
    intro x hx
    have hxr := mem_support_hWalk hx
    have hxx : q.1 ≤ x.1 ∧ x.1 ≤ R - 1 := by rcases hxr.2 with h | h <;> omega
    have hxhi : dotZ ξ b ≤ dotZ ξ x := by
      rw [← hq]
      dsimp [dotZ]
      rw [hxr.1]
      nlinarith [hxx.1]
    have hxp : x ∉ p.support := by
      intro hxp
      have hh := (hp x hxp).2
      have he : x.1 = q.1 := by
        dsimp [dotZ] at hh hq
        rw [hxr.1] at hh
        nlinarith [hxx.1]
      exact hqp ((Prod.ext he hxr.1) ▸ hxp)
    exact stripClosure_notMem_high hξ hab (by omega) (by omega) (by omega) (by omega)
      (by omega) hxhi (by rw [hxr.1]; exact hqb) hxp
  rw [winding_eq_of_walk (stripClosure p L R B) r hr]
  exact stripClosure_winding_right p hpR (by omega) hqB.le

end AhlbergHoffman.A2.PartC
