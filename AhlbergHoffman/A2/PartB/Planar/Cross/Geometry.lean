/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Cocycle

/-!
# Faces of a boundary dart of a box

The face of a dart of `∂K_n` that has no corner of sup-norm `n + 1` lies in `K_n`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB

open AhlbergHoffman.Planar

/-- Bounds on the coordinates of a point of sup-norm at most `n`. -/
private theorem other_face_abs_bounds {x y n : ℤ} (h : max |x| |y| = n) :
    -n ≤ x ∧ x ≤ n ∧ -n ≤ y ∧ y ≤ n := by
  have hx := abs_le'.1 ((le_max_left |x| |y|).trans h.le)
  have hy := abs_le'.1 ((le_max_right |x| |y|).trans h.le)
  omega

/-- A point of sup-norm `n` has a coordinate equal to `n` or `-n`. -/
private theorem other_face_abs_attained {x y n : ℤ} (h : max |x| |y| = n) :
    x = n ∨ x = -n ∨ y = n ∨ y = -n := by
  rcases max_choice |x| |y| with h' | h'
  · have h2 : |x| = n := h'.symm.trans h
    clear h h'
    rcases abs_choice x with h3 | h3 <;> omega
  · have h2 : |y| = n := h'.symm.trans h
    clear h h'
    rcases abs_choice y with h3 | h3 <;> omega

/-- A unit square at `o` has its lower-left corner within one of `o` in each coordinate. -/
private theorem other_face_coord_bounds (o : ℤ × ℤ) (i : Fin 4) :
    o.1 - 1 ≤ (face o i).1 ∧ (face o i).1 ≤ o.1 ∧ o.2 - 1 ≤ (face o i).2 ∧
      (face o i).2 ≤ o.2 := by
  fin_cases i <;> simp [face]

theorem other_face_in_box_0 {n : ℤ} {a : ℤ × ℤ} (ha : max |a.1| |a.2| = n)
    (hb : max |(a + unitVec 0).1| |(a + unitVec 0).2| = n) {s o t : ℤ × ℤ} {i : Fin 4}
    (hs : s = face a 0 ∨ s = face a (0 - 1)) (ht : t = face a 0 ∨ t = face a (0 - 1))
    (hts : t ≠ s) (hi : face o i = s) (ho : max |o.1| |o.2| = n + 1) :
    -n ≤ t.1 ∧ t.1 ≤ n - 1 ∧ -n ≤ t.2 ∧ t.2 ≤ n - 1 := by
  have hA := other_face_abs_bounds ha
  have hB : -n ≤ a.1 + 1 ∧ a.1 + 1 ≤ n ∧ -n ≤ a.2 + 0 ∧ a.2 + 0 ≤ n := other_face_abs_bounds hb
  have hO := other_face_abs_attained ho
  have hF := other_face_coord_bounds o i
  rw [hi] at hF
  have e : (0 : Fin 4) - 1 = 3 := rfl
  rw [e] at hs ht
  have hs' : (s.1 = a.1 ∧ s.2 = a.2) ∨ (s.1 = a.1 - 0 ∧ s.2 = a.2 - 1) := by
    rcases hs with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  have ht' : (t.1 = a.1 ∧ t.2 = a.2) ∨ (t.1 = a.1 - 0 ∧ t.2 = a.2 - 1) := by
    rcases ht with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht'
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts
  · omega
  · omega
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts

theorem other_face_in_box_1 {n : ℤ} {a : ℤ × ℤ} (ha : max |a.1| |a.2| = n)
    (hb : max |(a + unitVec 1).1| |(a + unitVec 1).2| = n) {s o t : ℤ × ℤ} {i : Fin 4}
    (hs : s = face a 1 ∨ s = face a (1 - 1)) (ht : t = face a 1 ∨ t = face a (1 - 1))
    (hts : t ≠ s) (hi : face o i = s) (ho : max |o.1| |o.2| = n + 1) :
    -n ≤ t.1 ∧ t.1 ≤ n - 1 ∧ -n ≤ t.2 ∧ t.2 ≤ n - 1 := by
  have hA := other_face_abs_bounds ha
  have hB : -n ≤ a.1 + 0 ∧ a.1 + 0 ≤ n ∧ -n ≤ a.2 + 1 ∧ a.2 + 1 ≤ n := other_face_abs_bounds hb
  have hO := other_face_abs_attained ho
  have hF := other_face_coord_bounds o i
  rw [hi] at hF
  have e : (1 : Fin 4) - 1 = 0 := rfl
  rw [e] at hs ht
  have hs' : (s.1 = a.1 - 1 ∧ s.2 = a.2 - 0) ∨ (s.1 = a.1 ∧ s.2 = a.2) := by
    rcases hs with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  have ht' : (t.1 = a.1 - 1 ∧ t.2 = a.2 - 0) ∨ (t.1 = a.1 ∧ t.2 = a.2) := by
    rcases ht with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht'
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts
  · omega
  · omega
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts

theorem other_face_in_box_2 {n : ℤ} {a : ℤ × ℤ} (ha : max |a.1| |a.2| = n)
    (hb : max |(a + unitVec 2).1| |(a + unitVec 2).2| = n) {s o t : ℤ × ℤ} {i : Fin 4}
    (hs : s = face a 2 ∨ s = face a (2 - 1)) (ht : t = face a 2 ∨ t = face a (2 - 1))
    (hts : t ≠ s) (hi : face o i = s) (ho : max |o.1| |o.2| = n + 1) :
    -n ≤ t.1 ∧ t.1 ≤ n - 1 ∧ -n ≤ t.2 ∧ t.2 ≤ n - 1 := by
  have hA := other_face_abs_bounds ha
  have hB : -n ≤ a.1 + -1 ∧ a.1 + -1 ≤ n ∧ -n ≤ a.2 + 0 ∧ a.2 + 0 ≤ n := other_face_abs_bounds hb
  have hO := other_face_abs_attained ho
  have hF := other_face_coord_bounds o i
  rw [hi] at hF
  have e : (2 : Fin 4) - 1 = 1 := rfl
  rw [e] at hs ht
  have hs' : (s.1 = a.1 - 1 ∧ s.2 = a.2 - 1) ∨ (s.1 = a.1 - 1 ∧ s.2 = a.2 - 0) := by
    rcases hs with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  have ht' : (t.1 = a.1 - 1 ∧ t.2 = a.2 - 1) ∨ (t.1 = a.1 - 1 ∧ t.2 = a.2 - 0) := by
    rcases ht with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht'
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts
  · omega
  · omega
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts

theorem other_face_in_box_3 {n : ℤ} {a : ℤ × ℤ} (ha : max |a.1| |a.2| = n)
    (hb : max |(a + unitVec 3).1| |(a + unitVec 3).2| = n) {s o t : ℤ × ℤ} {i : Fin 4}
    (hs : s = face a 3 ∨ s = face a (3 - 1)) (ht : t = face a 3 ∨ t = face a (3 - 1))
    (hts : t ≠ s) (hi : face o i = s) (ho : max |o.1| |o.2| = n + 1) :
    -n ≤ t.1 ∧ t.1 ≤ n - 1 ∧ -n ≤ t.2 ∧ t.2 ≤ n - 1 := by
  have hA := other_face_abs_bounds ha
  have hB : -n ≤ a.1 + 0 ∧ a.1 + 0 ≤ n ∧ -n ≤ a.2 + -1 ∧ a.2 + -1 ≤ n := other_face_abs_bounds hb
  have hO := other_face_abs_attained ho
  have hF := other_face_coord_bounds o i
  rw [hi] at hF
  have e : (3 : Fin 4) - 1 = 2 := rfl
  rw [e] at hs ht
  have hs' : (s.1 = a.1 - 0 ∧ s.2 = a.2 - 1) ∨ (s.1 = a.1 - 1 ∧ s.2 = a.2 - 1) := by
    rcases hs with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  have ht' : (t.1 = a.1 - 0 ∧ t.2 = a.2 - 1) ∨ (t.1 = a.1 - 1 ∧ t.2 = a.2 - 1) := by
    rcases ht with h | h
    · exact Or.inl (Prod.ext_iff.1 h)
    · exact Or.inr (Prod.ext_iff.1 h)
  rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht'
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts
  · omega
  · omega
  · exact absurd (Prod.ext (ht'.1.trans hs'.1.symm) (ht'.2.trans hs'.2.symm)) hts

/-- For a dart on `∂K_n`, if one face has a corner of sup-norm `n + 1`, the other face lies in the
closed box `[-n, n]²`, with lower-left corner in `[-n, n - 1]²`. -/
theorem other_face_in_box {n : ℤ} {a : ℤ × ℤ} {δ : Fin 4} (ha : max |a.1| |a.2| = n)
    (hb : max |(a + unitVec δ).1| |(a + unitVec δ).2| = n) {s o t : ℤ × ℤ} {i : Fin 4}
    (hs : s = face a δ ∨ s = face a (δ - 1)) (ht : t = face a δ ∨ t = face a (δ - 1))
    (hts : t ≠ s) (hi : face o i = s) (ho : max |o.1| |o.2| = n + 1) :
    -n ≤ t.1 ∧ t.1 ≤ n - 1 ∧ -n ≤ t.2 ∧ t.2 ≤ n - 1 := by
  fin_cases δ
  · exact other_face_in_box_0 ha hb hs ht hts hi ho
  · exact other_face_in_box_1 ha hb hs ht hts hi ho
  · exact other_face_in_box_2 ha hb hs ht hts hi ho
  · exact other_face_in_box_3 ha hb hs ht hts hi ho

/-- The square at a vertex of `K_n` pointing into the box, with lower-left corner in `[-n, n-1]²`. -/
theorem exists_square_in_box {n : ℤ} (hn : 1 ≤ n) {g : ℤ × ℤ} (hg : max |g.1| |g.2| = n) :
    ∃ L : ℤ × ℤ, (g.1 = L.1 ∨ g.1 = L.1 + 1) ∧ (g.2 = L.2 ∨ g.2 = L.2 + 1) ∧ -n ≤ L.1 ∧
      L.1 ≤ n - 1 ∧ -n ≤ L.2 ∧ L.2 ≤ n - 1 := by
  simp only [abs_eq_max_neg] at hg
  refine ⟨(if g.1 = n then n - 1 else g.1, if g.2 = n then n - 1 else g.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only; split_ifs <;> omega

end AhlbergHoffman.A2.PartB
