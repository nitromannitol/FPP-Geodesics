/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Frames
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Determinants

/-!
# Quarter-turn frames preserve the circular order of ends
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartA

open R418 Planar

noncomputable def frameTurn : ℕ → Frame
  | 0 => Frame.std
  | n + 1 => (frameTurn n).turn

theorem frameTurn_determinant (n : ℕ) :
    complexDet (planeToComplex (frameTurn n).e₁) (planeToComplex (frameTurn n).e₂) = 1 := by
  have hturn (F : Frame) : complexDet (planeToComplex (-F.e₂)) (planeToComplex F.e₁) =
      complexDet (planeToComplex F.e₁) (planeToComplex F.e₂) := by
    simp only [complexDet, planeToComplex, PiLp.neg_apply]
    ring
  induction n with
  | zero => simp [frameTurn, complexDet, planeToComplex, Frame.std]
  | succ n ih =>
    change complexDet (planeToComplex (-(frameTurn n).e₂)) (planeToComplex (frameTurn n).e₁) = 1
    rw [hturn, ih]

theorem frameTurn_ray_succ (n : ℕ) (g : ℕ → ℤ × ℤ) :
    (frameTurn (n + 1)).R ∘ g = rot90 ∘ ((frameTurn n).R ∘ g) := by
  funext k
  simp only [Function.comp_apply, frameTurn, Frame.turn, AddEquiv.trans_apply,
    turnAdd_apply, rot90_apply]

theorem isLastVisit_rot90_iff {g : ℕ → ℤ × ℤ} {n k : ℕ} :
    IsLastVisit (rot90 ∘ g) n k ↔ IsLastVisit g n k := by
  have hmax (z : ℤ × ℤ) : max |(rot90 z).1| |(rot90 z).2| = max |z.1| |z.2| := by
    simp only [rot90_apply, abs_neg, max_comm]
  simp only [IsLastVisit, Function.comp_apply, hmax]

theorem argCCW_rot90_iff {a b c : ℤ × ℤ} :
    ArgCCW ⟨((rot90 a).1 : ℝ), ((rot90 a).2 : ℝ)⟩
      ⟨((rot90 b).1 : ℝ), ((rot90 b).2 : ℝ)⟩ ⟨((rot90 c).1 : ℝ), ((rot90 c).2 : ℝ)⟩ ↔
    ArgCCW ⟨(a.1 : ℝ), (a.2 : ℝ)⟩ ⟨(b.1 : ℝ), (b.2 : ℝ)⟩ ⟨(c.1 : ℝ), (c.2 : ℝ)⟩ := by
  have hC (z : ℤ × ℤ) : (⟨((rot90 z).1 : ℝ), ((rot90 z).2 : ℝ)⟩ : ℂ) =
      (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [rot90_apply, Complex.mul_re, Complex.mul_im]
  rw [hC a, hC b, hC c]
  by_cases ha : (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) = 0
  · simp [ha, ArgCCW]
  by_cases hb : (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) = 0
  · simp [hb, ArgCCW]
  by_cases hc : (⟨(c.1 : ℝ), (c.2 : ℝ)⟩ : ℂ) = 0
  · simp [hc, ArgCCW]
  exact argCCW_mul_right_iff ha hb hc Complex.I_ne_zero

theorem endsCCW_rot90_iff {a b c : ℕ → ℤ × ℤ} :
    EndsCCW (rot90 ∘ a) (rot90 ∘ b) (rot90 ∘ c) ↔ EndsCCW a b c := by
  constructor
  · intro ho
    filter_upwards [ho] with n hn
    obtain ⟨i, j, k, hi, hj, hk, harg⟩ := hn
    exact ⟨i, j, k, isLastVisit_rot90_iff.mp hi, isLastVisit_rot90_iff.mp hj,
      isLastVisit_rot90_iff.mp hk, argCCW_rot90_iff.mp harg⟩
  · intro ho
    filter_upwards [ho] with n hn
    obtain ⟨i, j, k, hi, hj, hk, harg⟩ := hn
    exact ⟨i, j, k, isLastVisit_rot90_iff.mpr hi, isLastVisit_rot90_iff.mpr hj,
      isLastVisit_rot90_iff.mpr hk, argCCW_rot90_iff.mpr harg⟩

theorem endsCCW_frameTurn_iff (n : ℕ) {a b c : ℕ → ℤ × ℤ} :
    EndsCCW ((frameTurn n).R ∘ a) ((frameTurn n).R ∘ b) ((frameTurn n).R ∘ c) ↔ EndsCCW a b c := by
  induction n with
  | zero => simp only [frameTurn, Frame.std, AddEquiv.coe_refl, Function.id_comp]
  | succ n ih => rw [frameTurn_ray_succ, frameTurn_ray_succ, frameTurn_ray_succ,
      endsCCW_rot90_iff, ih]

theorem exists_frameTurn_pos {p : Plane} (hp : p ≠ 0) :
    ∃ n : ℕ, n ≤ 3 ∧ 0 < frameCoordinates (frameTurn n) p 0 := by
  by_cases hx : 0 < p 0
  · exact ⟨0, by decide, by simpa [frameCoordinates_fst, frameTurn, Frame.std, Convex.inner_eq] using hx⟩
  by_cases hx' : p 0 < 0
  · exact ⟨2, by decide, by simpa [frameCoordinates_fst, frameTurn, Frame.turn,
      Frame.std, Convex.inner_eq] using neg_pos.mpr hx'⟩
  have hx0 : p 0 = 0 := le_antisymm (le_of_not_gt hx) (le_of_not_gt hx')
  have hy : p 1 ≠ 0 := by
    intro hy
    apply hp
    exact (Convex.eq_iff p 0).mpr ⟨hx0, hy⟩
  rcases lt_or_gt_of_ne hy with hy | hy
  · exact ⟨1, by decide, by simpa [frameCoordinates_fst, frameTurn, Frame.turn,
      Frame.std, Convex.inner_eq] using neg_pos.mpr hy⟩
  · exact ⟨3, by decide, by simpa [frameCoordinates_fst, frameTurn, Frame.turn,
      Frame.std, Convex.inner_eq] using hy⟩

end AhlbergHoffman.A2.PartA
