/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.Infra.Planar.TreeAngle
import Mathlib.Tactic.Linarith

/-!
# Boundary angles and outward steps of a square
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem inClosedBox_iff_max_abs_le {r : ℤ} {z : ℤ × ℤ} :
    Planar.InClosedBox r z ↔ max |z.1| |z.2| ≤ r := by
  simp only [Planar.InClosedBox, max_le_iff, abs_le]
  tauto

theorem boundary_iff_max_abs_eq {r : ℤ} {z : ℤ × ℤ} :
    Planar.InClosedBox r z ∧ ¬ Planar.InBox r z ↔ max |z.1| |z.2| = r := by
  rw [inClosedBox_iff_max_abs_le]
  rw [show Planar.InBox r z ↔ max |z.1| |z.2| < r by
    simp only [Planar.InBox, max_lt_iff, abs_lt]; tauto]
  omega

theorem argCCW_iff_sbtw_latticeAngle {a b c : ℤ × ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ArgCCW ⟨(a.1 : ℝ), (a.2 : ℝ)⟩ ⟨(b.1 : ℝ), (b.2 : ℝ)⟩
      ⟨(c.1 : ℝ), (c.2 : ℝ)⟩ ↔
      sbtw (Planar.latticeAngle a) (Planar.latticeAngle b) (Planar.latticeAngle c) := by
  have hza := Planar.complex_mk_ne_zero ha
  have hzb := Planar.complex_mk_ne_zero hb
  have hzc := Planar.complex_mk_ne_zero hc
  let za : ℂ := ⟨(a.1 : ℝ), (a.2 : ℝ)⟩
  let zb : ℂ := ⟨(b.1 : ℝ), (b.2 : ℝ)⟩
  let zc : ℂ := ⟨(c.1 : ℝ), (c.2 : ℝ)⟩
  have hforward : ∀ x y z : ℂ,
      (x.arg < y.arg ∧ y.arg < z.arg) ∨ (y.arg < z.arg ∧ z.arg < x.arg) ∨
        (z.arg < x.arg ∧ x.arg < y.arg) →
        sbtw (x.arg : Real.Angle) (y.arg : Real.Angle) (z.arg : Real.Angle) := by
    intro x y z h
    rcases h with ⟨hxy, hyz⟩ | ⟨hyz, hzx⟩ | ⟨hzx, hxy⟩
    · exact Planar.sbtw_coe_angle hxy hyz
        (by have := x.neg_pi_lt_arg; have := z.arg_le_pi; linarith)
    · exact (Planar.sbtw_coe_angle hyz hzx
        (by have := y.neg_pi_lt_arg; have := x.arg_le_pi; linarith)).cyclic_right
    · exact (Planar.sbtw_coe_angle hzx hxy
        (by have := z.neg_pi_lt_arg; have := y.arg_le_pi; linarith)).cyclic_left
  change (za ≠ 0 ∧ zb ≠ 0 ∧ zc ≠ 0 ∧ _) ↔
    sbtw (za.arg : Real.Angle) (zb.arg : Real.Angle) (zc.arg : Real.Angle)
  constructor
  · exact fun h => hforward za zb zc h.2.2.2
  · intro h
    refine ⟨hza, hzb, hzc, ?_⟩
    have hab : za.arg ≠ zb.arg := fun e => by
      have he : (za.arg : Real.Angle) = zb.arg := congrArg (fun t : ℝ => (t : Real.Angle)) e
      exact sbtw_irrefl_left (he ▸ h)
    have hbc : zb.arg ≠ zc.arg := fun e => by
      have he : (zb.arg : Real.Angle) = zc.arg := congrArg (fun t : ℝ => (t : Real.Angle)) e
      exact sbtw_irrefl_right (he ▸ h)
    have hac : za.arg ≠ zc.arg := fun e => by
      have he : (za.arg : Real.Angle) = zc.arg := congrArg (fun t : ℝ => (t : Real.Angle)) e
      exact sbtw_irrefl_left_right (he ▸ h)
    by_contra hn
    have hrev : (za.arg < zc.arg ∧ zc.arg < zb.arg) ∨
        (zc.arg < zb.arg ∧ zb.arg < za.arg) ∨ (zb.arg < za.arg ∧ za.arg < zc.arg) := by
      rcases lt_or_gt_of_ne hab with hab | hab <;>
        rcases lt_or_gt_of_ne hbc with hbc | hbc <;>
        rcases lt_or_gt_of_ne hac with hac | hac
      · exact (hn (Or.inl ⟨hab, hbc⟩)).elim
      · exact (hn (Or.inl ⟨hab, hbc⟩)).elim
      · exact Or.inl ⟨hac, hbc⟩
      · exact (hn (Or.inr (Or.inr ⟨hac, hab⟩))).elim
      · exact Or.inr (Or.inr ⟨hab, hac⟩)
      · exact (hn (Or.inr (Or.inl ⟨hbc, hac⟩))).elim
      · exact Or.inr (Or.inl ⟨hbc, hab⟩)
      · exact Or.inr (Or.inl ⟨hbc, hab⟩)
    exact sbtw_asymm h ((hforward za zc zb hrev).cyclic_left)

end AhlbergHoffman.A2.PartA

namespace AhlbergHoffman.Planar

/-- Three distinct boundary points have positions in a single clockwise traversal. -/
theorem exists_boundary_positions {r : ℤ} (hr : 0 < r) {a b c : ℤ × ℤ}
    (ha : InClosedBox r a ∧ ¬ InBox r a) (hb : InClosedBox r b ∧ ¬ InBox r b)
    (hc : InClosedBox r c ∧ ¬ InBox r c) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ (s : ℤ) (L M : ℕ), 0 < L ∧ 0 < M ∧ L ≠ M ∧ (L : ℤ) < 8 * r ∧
      (M : ℤ) < 8 * r ∧ sqPt r s = a ∧ sqPt r (s + L) = b ∧ sqPt r (s + M) = c := by
  obtain ⟨s, -, -, hs⟩ := exists_sqPt_eq hr 0 ha.1 ha.2
  rw [zero_add] at hs
  obtain ⟨L, hL, hLr, hp⟩ := exists_sqPt_eq hr s hb.1 hb.2
  obtain ⟨M, hM, hMr, hq⟩ := exists_sqPt_eq hr s hc.1 hc.2
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hL
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hM
  have hLp : 0 < L := by
    by_contra h
    have h0 : L = 0 := by omega
    subst L
    simp only [Nat.cast_zero, add_zero] at hp
    exact hab (hs.symm.trans hp)
  have hMp : 0 < M := by
    by_contra h
    have h0 : M = 0 := by omega
    subst M
    simp only [Nat.cast_zero, add_zero] at hq
    exact hac (hs.symm.trans hq)
  have hne : L ≠ M := fun he => hbc (hp.symm.trans (he ▸ hq))
  exact ⟨s, L, M, hLp, hMp, hne, hLr, hMr, hs, hp, hq⟩

/-- On a window of one clockwise traversal, counterclockwise order reverses the
order of the two noninitial positions. -/
theorem sbtw_latticeAngle_sqPt_iff {r s : ℤ} (hr : 0 < r) {L M : ℕ}
    (hL : 0 < L) (hM : 0 < M) (hLr : (L : ℤ) < 8 * r) (hMr : (M : ℤ) < 8 * r) :
    sbtw (latticeAngle (sqPt r s)) (latticeAngle (sqPt r (s + L)))
      (latticeAngle (sqPt r (s + M))) ↔ M < L := by
  rcases lt_trichotomy M L with h | rfl | h
  · have hs := (sbtw_latticeAngle_sqPt hr (s := s) (s₁ := s + M) (s₂ := s + L)
      (by omega) (by omega) (by omega)).cyclic_right
    exact ⟨fun _ => h, fun _ => hs⟩
  · exact ⟨fun hs => False.elim (sbtw_irrefl_right hs), fun h => False.elim (lt_irrefl _ h)⟩
  · have hs := (sbtw_latticeAngle_sqPt hr (s := s) (s₁ := s + L) (s₂ := s + M)
      (by omega) (by omega) (by omega))
    exact ⟨fun hc => False.elim (sbtw_asymm hc hs), fun hc => False.elim (h.asymm hc)⟩

theorem sbtw_latticeAngle_or_of_boundary {r : ℤ} (hr : 0 < r) {a b c : ℤ × ℤ}
    (ha : InClosedBox r a ∧ ¬ InBox r a) (hb : InClosedBox r b ∧ ¬ InBox r b)
    (hc : InClosedBox r c ∧ ¬ InBox r c) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sbtw (latticeAngle a) (latticeAngle b) (latticeAngle c) ∨
      sbtw (latticeAngle a) (latticeAngle c) (latticeAngle b) := by
  obtain ⟨s, L, M, hL, hM, hne, hLr, hMr, rfl, rfl, rfl⟩ :=
    exists_boundary_positions hr ha hb hc hab hbc hac
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr ((sbtw_latticeAngle_sqPt_iff hr hM hL hMr hLr).mpr h)
  · exact Or.inl ((sbtw_latticeAngle_sqPt_iff hr hL hM hLr hMr).mpr h)

theorem ccwSBtw_sqPt0_outward {r m : ℤ} (hr : 0 < r) (hm : 0 < m) (hm' : m < 8 * r)
    {y : ℤ × ℤ} (hy : squareLattice.Adj (sqPt0 r m) y) (hout : ¬ InClosedBox r y) :
    CcwSBtw (sqPt0 r (m + 1) - sqPt0 r m) (y - sqPt0 r m)
      (sqPt0 r (m - 1) - sqPt0 r m) := by
  obtain ⟨i, rfl⟩ := adj_iff_exists_unitVec.mp hy
  rcases lt_trichotomy m (2 * r) with h | h | h
  · simp only [sqPt0_east (r := r) (m := m) (by omega),
      sqPt0_east (r := r) (m := m + 1) (by omega),
      sqPt0_east (r := r) (m := m - 1) (by omega)] at *
    have hn : ((r, r - (m + 1)) : ℤ × ℤ) - (r, r - m) = unitVec 3 := by
      ext <;> simp [unitVec]
    have hp : ((r, r - (m - 1)) : ℤ × ℤ) - (r, r - m) = unitVec 1 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  · subst m
    simp only [sqPt0_east (r := r) (m := 2 * r) (by omega),
      sqPt0_south (r := r) (m := 2 * r + 1) (by omega) (by omega),
      sqPt0_east (r := r) (m := 2 * r - 1) (by omega)] at *
    have hn : ((3 * r - (2 * r + 1), -r) : ℤ × ℤ) - (r, r - 2 * r) = unitVec 2 := by
      ext <;> simp [unitVec] <;> omega
    have hp : ((r, r - (2 * r - 1)) : ℤ × ℤ) - (r, r - 2 * r) = unitVec 1 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  rcases lt_trichotomy m (4 * r) with h' | h' | h'
  · simp only [sqPt0_south (r := r) (m := m) (by omega) (by omega),
      sqPt0_south (r := r) (m := m + 1) (by omega) (by omega),
      sqPt0_south (r := r) (m := m - 1) (by omega) (by omega)] at *
    have hn : ((3 * r - (m + 1), -r) : ℤ × ℤ) - (3 * r - m, -r) = unitVec 2 := by
      ext <;> simp [unitVec]
    have hp : ((3 * r - (m - 1), -r) : ℤ × ℤ) - (3 * r - m, -r) = unitVec 0 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  · subst m
    simp only [sqPt0_south (r := r) (m := 4 * r) (by omega) (by omega),
      sqPt0_west (r := r) (m := 4 * r + 1) hr (by omega) (by omega),
      sqPt0_south (r := r) (m := 4 * r - 1) (by omega) (by omega)] at *
    have hn : ((-r, 4 * r + 1 - 5 * r) : ℤ × ℤ) - (3 * r - 4 * r, -r) = unitVec 1 := by
      ext <;> simp [unitVec] <;> omega
    have hp : ((3 * r - (4 * r - 1), -r) : ℤ × ℤ) - (3 * r - 4 * r, -r) = unitVec 0 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  rcases lt_trichotomy m (6 * r) with h'' | h'' | h''
  · simp only [sqPt0_west (r := r) (m := m) hr (by omega) (by omega),
      sqPt0_west (r := r) (m := m + 1) hr (by omega) (by omega),
      sqPt0_west (r := r) (m := m - 1) hr (by omega) (by omega)] at *
    have hn : ((-r, m + 1 - 5 * r) : ℤ × ℤ) - (-r, m - 5 * r) = unitVec 1 := by
      ext <;> simp [unitVec]
    have hp : ((-r, m - 1 - 5 * r) : ℤ × ℤ) - (-r, m - 5 * r) = unitVec 3 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  · subst m
    simp only [sqPt0_west (r := r) (m := 6 * r) hr (by omega) (by omega),
      sqPt0_north (r := r) (m := 6 * r + 1) hr (by omega),
      sqPt0_west (r := r) (m := 6 * r - 1) hr (by omega) (by omega)] at *
    have hn : ((6 * r + 1 - 7 * r, r) : ℤ × ℤ) - (-r, 6 * r - 5 * r) = unitVec 0 := by
      ext <;> simp [unitVec] <;> omega
    have hp : ((-r, 6 * r - 1 - 5 * r) : ℤ × ℤ) - (-r, 6 * r - 5 * r) = unitVec 3 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  · simp only [sqPt0_north (r := r) (m := m) hr (by omega),
      sqPt0_north (r := r) (m := m + 1) hr (by omega),
      sqPt0_north (r := r) (m := m - 1) hr (by omega)] at *
    have hn : ((m + 1 - 7 * r, r) : ℤ × ℤ) - (m - 7 * r, r) = unitVec 0 := by
      ext <;> simp [unitVec]
    have hp : ((m - 1 - 7 * r, r) : ℤ × ℤ) - (m - 7 * r, r) = unitVec 2 := by
      ext <;> simp [unitVec]
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)

/-- The clockwise boundary turns strictly before any step out of the closed square,
when directions are ranked after the step back. -/
theorem ccwSBtw_sqPt_outward {r : ℤ} (hr : 0 < r) (s : ℤ) {y : ℤ × ℤ}
    (hy : squareLattice.Adj (sqPt r s) y) (hout : ¬ InClosedBox r y) :
    CcwSBtw (sqPt r (s + 1) - sqPt r s) (y - sqPt r s)
      (sqPt r (s - 1) - sqPt r s) := by
  have hbound := emod_bounds hr s
  have hpred : sqPt r (s - 1) =
      if s % (8 * r) = 0 then sqPt0 r (8 * r - 1)
      else sqPt0 r (s % (8 * r) - 1) := by
    split_ifs with hz
    · rw [sqPt]
      congr 1
      have h := emod_add_one (show 1 < 8 * r by omega) (s - 1)
      rw [sub_add_cancel, hz] at h
      have := (emod_bounds hr (s - 1)).1
      omega
    · exact sqPt_pred hr (by omega)
  rw [sqPt_succ hr, hpred, sqPt]
  rw [sqPt] at hy
  by_cases hz : s % (8 * r) = 0
  · rw [ite_eq_left hz, hz]
    rw [hz, sqPt0_east (by omega)] at hy
    obtain ⟨i, rfl⟩ := adj_iff_exists_unitVec.mp hy
    rw [sqPt0_east (by omega), sqPt0_east (by omega), sqPt0_north hr (by omega)]
    have hn : ((r, r - (0 + 1)) : ℤ × ℤ) - (r, r - 0) = unitVec 3 := by
      ext <;> simp [unitVec]
    have hp : ((8 * r - 1 - 7 * r, r) : ℤ × ℤ) - (r, r - 0) = unitVec 2 := by
      apply Prod.ext
      · change 8 * r - 1 - 7 * r - r = -1
        omega
      · change r - (r - 0) = 0
        omega
    rw [hn, hp, add_sub_cancel_left, CcwSBtw, dirIndex_unitVec, dirIndex_unitVec, dirIndex_unitVec]
    fin_cases i <;> first | decide |
      (exfalso; simp only [InClosedBox, unitVec, Prod.mk_add_mk] at hout; omega)
  · rw [ite_eq_right hz]
    exact ccwSBtw_sqPt0_outward hr (by omega) hbound.2 hy hout

end AhlbergHoffman.Planar
