/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Angles
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Geometry

/-! # A radial direction on the clockwise boundary arc -/

@[expose] public section

open Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

open InnerCone

theorem argCCW_not_repeat_left (a b : ℂ) : ¬ ArgCCW a a b := by
  unfold ArgCCW
  grind

theorem argCCW_not_repeat_right (a b : ℂ) : ¬ ArgCCW a b b := by
  unfold ArgCCW
  grind

theorem complexOfPlane_ne_zero {p : Plane} (hp : p ≠ 0) : complexOfPlane p ≠ 0 :=
  fun he => hp (complexOfPlane.injective (he.trans complexOfPlane.map_zero.symm))

theorem arg_normalize {p : Plane} (hp : p ≠ 0) :
    (complexOfPlane (normalize p)).arg = (complexOfPlane p).arg := by
  rw [normalize, map_smul, Complex.real_smul]
  exact Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hp))

theorem argCCW_normalize_iff {a b c : Plane} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ArgCCW (complexOfPlane (normalize a)) (complexOfPlane (normalize b))
      (complexOfPlane (normalize c)) ↔
    ArgCCW (complexOfPlane a) (complexOfPlane b) (complexOfPlane c) := by
  have hn {p : Plane} (hp : p ≠ 0) : normalize p ≠ 0 := by
    intro he
    have hh := normalize_norm hp
    rw [he, norm_zero] at hh
    norm_num at hh
  rw [ArgCCW, ArgCCW, and_iff_right (complexOfPlane_ne_zero (hn ha)),
    and_iff_right (complexOfPlane_ne_zero (hn hb)),
    and_iff_right (complexOfPlane_ne_zero (hn hc)),
    and_iff_right (complexOfPlane_ne_zero ha), and_iff_right (complexOfPlane_ne_zero hb),
    and_iff_right (complexOfPlane_ne_zero hc)]
  rw [arg_normalize ha, arg_normalize hb, arg_normalize hc]

theorem smul_mem_boundary {z : ℤ × ℤ} {m : ℤ} (hm : 0 < m) :
    InClosedBox (m * max |z.1| |z.2|) (m • z) ∧
      ¬ InBox (m * max |z.1| |z.2|) (m • z) := by
  let s := max |z.1| |z.2|
  have h1 := abs_le.mp (le_max_left |z.1| |z.2|)
  have h2 := abs_le.mp (le_max_right |z.1| |z.2|)
  have he : s = |z.1| ∨ s = |z.2| := max_choice _ _
  have hsmul : m • z = (m * z.1, m * z.2) := by
    apply Prod.ext
    · change m • z.1 = m * z.1
      simp only [zsmul_eq_mul, Int.cast_id]
    · change m • z.2 = m * z.2
      simp only [zsmul_eq_mul, Int.cast_id]
  rw [hsmul]
  change (-(m * s) ≤ m * z.1 ∧ m * z.1 ≤ m * s ∧
    -(m * s) ≤ m * z.2 ∧ m * z.2 ≤ m * s) ∧
    ¬ (-(m * s) < m * z.1 ∧ m * z.1 < m * s ∧
      -(m * s) < m * z.2 ∧ m * z.2 < m * s)
  constructor
  · change -s ≤ z.1 ∧ z.1 ≤ s at h1
    change -s ≤ z.2 ∧ z.2 ≤ s at h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 hm.le]
    · exact mul_le_mul_of_nonneg_left h1.2 hm.le
    · nlinarith [mul_le_mul_of_nonneg_left h2.1 hm.le]
    · exact mul_le_mul_of_nonneg_left h2.2 hm.le
  · intro h
    rcases he with he | he
    · rcases le_or_gt 0 z.1 with hz | hz
      · rw [abs_of_nonneg hz] at he
        rw [he] at h
        nlinarith only [h.2.1]
      · rw [abs_of_neg hz] at he
        rw [he] at h
        nlinarith only [h.1]
    · rcases le_or_gt 0 z.2 with hz | hz
      · rw [abs_of_nonneg hz] at he
        rw [he] at h
        nlinarith only [h.2.2.2]
      · rw [abs_of_neg hz] at he
        rw [he] at h
        nlinarith only [h.2.2.1]

theorem sqPt_index_lt {r s : ℤ} (hr : 0 < r) {L j : ℕ}
    (hL : 0 < L) (hj8 : (j : ℤ) < 8 * r)
    (h : ArgCCW (complexOfPlane (toPlane (sqPt r (s + L))))
      (complexOfPlane (toPlane (sqPt r (s + j)))) (complexOfPlane (toPlane (sqPt r s)))) :
    0 < j ∧ j < L := by
  have hh : sbtw (latticeAngle (sqPt r (s + L)))
      (latticeAngle (sqPt r (s + j))) (latticeAngle (sqPt r s)) := by
    apply (argCCW_iff_sbtw_latticeAngle (sqPt_ne_zero hr _)
      (sqPt_ne_zero hr _) (sqPt_ne_zero hr _)).mp
    simpa [complexOfPlane_apply, toPlane] using h
  have hj0 : 0 < j := by
    by_contra hn
    have he : j = 0 := by omega
    simp only [he, Nat.cast_zero, add_zero] at hh
    exact sbtw_irrefl_right hh
  refine ⟨hj0, ?_⟩
  by_contra hn
  have hneq : j ≠ L := by
    intro he
    subst j
    exact sbtw_irrefl_left hh
  have hLj : L < j := by omega
  have hrev := sbtw_latticeAngle_sqPt hr (s := s) (s₁ := s + L) (s₂ := s + j)
    (by omega) (by omega) (by omega)
  exact hrev.not_sbtw hh.cyclic_right

end AhlbergHoffman.A2.PartC.OuterConeArcs
