/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.R418.Basic.Plane

/-! # Elementary sector estimates -/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

private theorem linearMap_toPlane_eval (L : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) :
    L (toPlane z) = (z.1 : ℝ) * L (toPlane (1, 0)) + (z.2 : ℝ) * L (toPlane (0, 1)) := by
  have h : toPlane z = (z.1 : ℝ) • toPlane (1, 0) + (z.2 : ℝ) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  rw [h, map_add, map_smul, map_smul]
  simp

private theorem argCCW_interval_split {a b c d : ℂ}
    (habd : ArgCCW a b d) (hbcd : ArgCCW b c d) :
    ArgCCW a b c ∧ ArgCCW a c d := by
  obtain ⟨ha, hb, hd, h₁⟩ := habd
  obtain ⟨_, hc, _, h₂⟩ := hbcd
  constructor
  · refine ⟨ha, hb, hc, ?_⟩
    rcases h₁ with h₁ | h₁ | h₁
    · rcases h₂ with h₂ | h₂ | h₂
      · exact Or.inl ⟨h₁.1, h₂.1⟩
      · linarith [h₁.2, h₂.2]
      · linarith [h₁.2, h₂.1]
    · rcases h₂ with h₂ | h₂ | h₂
      · exact Or.inr (Or.inl ⟨h₂.1, lt_trans h₂.2 h₁.2⟩)
      · linarith [h₁.1, h₂.2]
      · linarith [h₁.1, h₂.1]
    · rcases h₂ with h₂ | h₂ | h₂
      · linarith [h₁.1, h₁.2, h₂.2]
      · exact Or.inr (Or.inr ⟨lt_trans h₂.1 h₁.1, h₁.2⟩)
      · exact Or.inl ⟨h₁.2, h₂.2⟩
  · refine ⟨ha, hc, hd, ?_⟩
    rcases h₁ with h₁ | h₁ | h₁
    · rcases h₂ with h₂ | h₂ | h₂
      · exact Or.inl ⟨lt_trans h₁.1 h₂.1, h₂.2⟩
      · linarith [h₁.2, h₂.2]
      · linarith [h₁.2, h₂.1]
    · rcases h₂ with h₂ | h₂ | h₂
      · exact Or.inr (Or.inl ⟨h₂.2, h₁.2⟩)
      · linarith [h₁.1, h₂.2]
      · linarith [h₁.1, h₂.1]
    · rcases h₂ with h₂ | h₂ | h₂
      · linarith [h₁.1, h₁.2, h₂.2]
      · exact Or.inr (Or.inl ⟨h₂.1, h₁.1⟩)
      · exact Or.inr (Or.inr ⟨h₁.1, lt_trans h₁.2 h₂.2⟩)

/-- Two consecutive counterclockwise triples split the larger interval into two triples. -/
theorem endsCCW_interval_split {a b c d : ℕ → ℤ × ℤ}
    (habd : EndsCCW a b d) (hbcd : EndsCCW b c d) :
    EndsCCW a b c ∧ EndsCCW a c d := by
  have pointSplit {n : ℕ}
      (h₁ : ∃ i₁ i₂ i₄, IsLastVisit a n i₁ ∧ IsLastVisit b n i₂ ∧ IsLastVisit d n i₄ ∧
        ArgCCW ⟨((a i₁).1 : ℝ), ((a i₁).2 : ℝ)⟩ ⟨((b i₂).1 : ℝ), ((b i₂).2 : ℝ)⟩
          ⟨((d i₄).1 : ℝ), ((d i₄).2 : ℝ)⟩)
      (h₂ : ∃ j₂ j₃ j₄, IsLastVisit b n j₂ ∧ IsLastVisit c n j₃ ∧ IsLastVisit d n j₄ ∧
        ArgCCW ⟨((b j₂).1 : ℝ), ((b j₂).2 : ℝ)⟩ ⟨((c j₃).1 : ℝ), ((c j₃).2 : ℝ)⟩
          ⟨((d j₄).1 : ℝ), ((d j₄).2 : ℝ)⟩) :
      (∃ i₁ i₂ i₃, IsLastVisit a n i₁ ∧ IsLastVisit b n i₂ ∧ IsLastVisit c n i₃ ∧
        ArgCCW ⟨((a i₁).1 : ℝ), ((a i₁).2 : ℝ)⟩ ⟨((b i₂).1 : ℝ), ((b i₂).2 : ℝ)⟩
          ⟨((c i₃).1 : ℝ), ((c i₃).2 : ℝ)⟩) ∧
      (∃ i₁ i₃ i₄, IsLastVisit a n i₁ ∧ IsLastVisit c n i₃ ∧ IsLastVisit d n i₄ ∧
        ArgCCW ⟨((a i₁).1 : ℝ), ((a i₁).2 : ℝ)⟩ ⟨((c i₃).1 : ℝ), ((c i₃).2 : ℝ)⟩
          ⟨((d i₄).1 : ℝ), ((d i₄).2 : ℝ)⟩) := by
    obtain ⟨i₁, i₂, i₄, hi₁, hi₂, hi₄, harg₁⟩ := h₁
    obtain ⟨j₂, j₃, j₄, hj₂, hj₃, hj₄, harg₂⟩ := h₂
    have hij₂ : i₂ = j₂ := hi₂.unique hj₂
    have hij₄ : i₄ = j₄ := hi₄.unique hj₄
    rw [← hij₂] at hj₂ harg₂
    rw [← hij₄] at hj₄ harg₂
    obtain ⟨hargABc, hargAcd⟩ := argCCW_interval_split harg₁ harg₂
    exact ⟨⟨i₁, i₂, j₃, hi₁, hi₂, hj₃, hargABc⟩,
      ⟨i₁, j₃, i₄, hi₁, hj₃, hi₄, hargAcd⟩⟩
  constructor
  · filter_upwards [habd, hbcd] with n h₁ h₂
    exact (pointSplit h₁ h₂).1
  · filter_upwards [habd, hbcd] with n h₁ h₂
    exact (pointSplit h₁ h₂).2

/-- A positive determinant of the two slope normals puts the opposite of the first normal
counterclockwise between the second normal and the first. -/
theorem slopeCCW_s_neg_r_r_of_det_pos {r s : Plane →L[ℝ] ℝ}
    (hrs : 0 < r (toPlane (1, 0)) * s (toPlane (0, 1)) -
      r (toPlane (0, 1)) * s (toPlane (1, 0))) :
    SlopeCCW s (-r) r := by
  unfold SlopeCCW
  let u : ℂ := ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩
  let v : ℂ := ⟨s (toPlane (1, 0)), s (toPlane (0, 1))⟩
  have hdet : 0 < u.re * v.im - u.im * v.re := by
    simpa [u, v] using hrs
  have hu : u ≠ 0 := by
    intro hz
    have hr1 : u.re = 0 := congrArg Complex.re hz
    have hr2 : u.im = 0 := congrArg Complex.im hz
    rw [hr1, hr2] at hdet
    norm_num at hdet
  have hv : v ≠ 0 := by
    intro hz
    have hs1 : v.re = 0 := congrArg Complex.re hz
    have hs2 : v.im = 0 := congrArg Complex.im hz
    rw [hs1, hs2] at hdet
    norm_num at hdet
  have hnormu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnormv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let α := u.arg
  let β := v.arg
  let δ := β - α
  have hsin : 0 < Real.sin δ := by
    dsimp [δ, α, β]
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hu,
      Complex.cos_arg hv, Complex.sin_arg]
    have heq : v.im / ‖v‖ * (u.re / ‖u‖) - v.re / ‖v‖ * (u.im / ‖u‖) =
        (u.re * v.im - u.im * v.re) / (‖u‖ * ‖v‖) := by
      field_simp
    rw [heq]
    exact div_pos hdet (mul_pos hnormu hnormv)
  have hδbounds : -2 * Real.pi < δ ∧ δ < 2 * Real.pi := by
    have h := Complex.abs_arg_sub_arg_lt v u
    rw [abs_lt] at h
    constructor <;> dsimp [δ, α, β] <;> linarith [h.1, h.2]
  have hδcases : (0 < δ ∧ δ < Real.pi) ∨ (-2 * Real.pi < δ ∧ δ < -Real.pi) := by
    rcases lt_trichotomy δ 0 with hneg | heq | hpos
    · have hshiftpos : 0 < δ + 2 * Real.pi := by linarith [hδbounds.1]
      have hshiftlt : δ + 2 * Real.pi < 2 * Real.pi := by linarith
      have hshift : Real.sin (δ + 2 * Real.pi) = Real.sin δ := Real.sin_add_two_pi δ
      have hδlt : δ < -Real.pi := by
        by_contra hnot
        have hge : -Real.pi ≤ δ := le_of_not_gt hnot
        have hnonneg : 0 ≤ Real.sin (-δ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have heq : Real.sin (δ + 2 * Real.pi) = -Real.sin (-δ) := by
          rw [show δ + 2 * Real.pi = 2 * Real.pi - (-δ) by ring,
            Real.sin_two_pi_sub]
        rw [← hshift, heq] at hsin
        linarith
      exact Or.inr ⟨hδbounds.1, hδlt⟩
    · rw [heq, Real.sin_zero] at hsin
      norm_num at hsin
    · have hshift : Real.sin (δ - 2 * Real.pi) = Real.sin δ := Real.sin_sub_two_pi δ
      have hδlt : δ < Real.pi := by
        by_contra hnot
        have hge : Real.pi ≤ δ := le_of_not_gt hnot
        have hnonneg : 0 ≤ Real.sin (2 * Real.pi - δ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hδbounds.2])
        have heq : Real.sin δ = -Real.sin (2 * Real.pi - δ) := by
          calc
            Real.sin δ = Real.sin (δ - 2 * Real.pi) := hshift.symm
            _ = -Real.sin (2 * Real.pi - δ) := by
              rw [show δ - 2 * Real.pi = -(2 * Real.pi - δ) by ring, Real.sin_neg]
        rw [heq] at hsin
        linarith
      exact Or.inl ⟨hpos, hδlt⟩
  have hArg : ArgCCW v (-u) u := by
    have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
    refine ⟨hv, hneg, hu, ?_⟩
    rcases hδcases with ⟨hδpos, hδlt⟩ | ⟨hδlo, hδneg⟩
    · by_cases hαpos : 0 < α
      · have hγ : (-u).arg = α - Real.pi := by
          apply (Complex.arg_neg_eq_arg_sub_pi_iff).2
          have himnonneg : 0 ≤ u.im := Complex.arg_nonneg_iff.mp hαpos.le
          by_cases him : u.im = 0
          · right
            refine ⟨him, ?_⟩
            have hsin0 : Real.sin α = 0 := by
              dsimp [α]
              rw [Complex.sin_arg, him]
              simp
            have hαpi : α = Real.pi := by
              by_cases hEq : α = Real.pi
              · exact hEq
              · have hαlt : α < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi u) hEq
                have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hαlt).1 hsin0
                exact False.elim ((ne_of_gt hαpos) hzero)
            exact (Complex.arg_eq_pi_iff.mp hαpi).1
          · exact Or.inl (lt_of_le_of_ne himnonneg (Ne.symm him))
        have hαβ : α < β := by dsimp [δ] at hδpos; linarith
        right
        left
        constructor
        · rw [hγ]
          linarith [Real.pi_pos]
        · exact hαβ
      · have hαle : α ≤ 0 := le_of_not_gt hαpos
        have hγ : (-u).arg = α + Real.pi := by
          apply (Complex.arg_neg_eq_arg_add_pi_iff).2
          rcases lt_or_eq_of_le hαle with hαneg | hαzero
          · exact Or.inl (Complex.arg_neg_iff.mp hαneg)
          · right
            have hzero := Complex.arg_eq_zero_iff.mp hαzero
            refine ⟨hzero.2, ?_⟩
            rcases lt_or_eq_of_le hzero.1 with hre | hre
            · exact hre
            · exact False.elim (hu (Complex.ext hre.symm hzero.2))
        right
        right
        constructor
        · dsimp [δ] at hδpos
          linarith
        · rw [hγ]
          dsimp [δ] at hδlt
          linarith
    · have hαpos : 0 < α := by
        dsimp [δ] at hδneg
        have hβlo : -Real.pi < β := Complex.neg_pi_lt_arg v
        linarith
      have hγ : (-u).arg = α - Real.pi := by
        apply (Complex.arg_neg_eq_arg_sub_pi_iff).2
        have himnonneg : 0 ≤ u.im := Complex.arg_nonneg_iff.mp hαpos.le
        by_cases him : u.im = 0
        · right
          refine ⟨him, ?_⟩
          have hsin0 : Real.sin α = 0 := by
            dsimp [α]
            rw [Complex.sin_arg, him]
            simp
          have hαpi : α = Real.pi := by
            by_cases hEq : α = Real.pi
            · exact hEq
            · have hαlt : α < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi u) hEq
              have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hαlt).1 hsin0
              exact False.elim ((ne_of_gt hαpos) hzero)
          exact (Complex.arg_eq_pi_iff.mp hαpi).1
        · exact Or.inl (lt_of_le_of_ne himnonneg (Ne.symm him))
      left
      constructor
      · dsimp [δ] at hδneg
        rw [hγ]
        linarith
      · rw [hγ]
        linarith [Real.pi_pos]
  have huCoord : (⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩ : ℂ) = u := by rfl
  have hvCoord : (⟨s (toPlane (1, 0)), s (toPlane (0, 1))⟩ : ℂ) = v := by rfl
  have hnegCoord : (⟨(-r) (toPlane (1, 0)), (-r) (toPlane (0, 1))⟩ : ℂ) = -u := by
    apply Complex.ext <;> simp [u]
  rw [hvCoord, hnegCoord, huCoord]
  exact hArg

/-- An open cone cut out by two independent linear functionals contains a lattice direction. -/
theorem exists_lattice_vector_pos_of_det_pos {r s : Plane →L[ℝ] ℝ}
    (hrs : 0 < r (toPlane (1, 0)) * s (toPlane (0, 1)) -
      r (toPlane (0, 1)) * s (toPlane (1, 0))) :
    ∃ w : ℤ × ℤ, 0 < r (toPlane w) ∧ 0 < s (toPlane w) := by
  let a := r (toPlane (1, 0))
  let b := r (toPlane (0, 1))
  let c := s (toPlane (1, 0))
  let d := s (toPlane (0, 1))
  let D := a * d - b * c
  have hD : 0 < D := by simpa [D, a, b, c, d] using hrs
  let p : Plane := !₂[(d - b) / D, (a - c) / D]
  have hp : p = ((d - b) / D) • toPlane (1, 0) + ((a - c) / D) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [p, toPlane]
  have hrp : r p = 1 := by
    rw [hp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    change ((d - b) / D) * a + ((a - c) / D) * b = 1
    field_simp [ne_of_gt hD]
    dsimp [D]
    ring
  have hsp : s p = 1 := by
    rw [hp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    change ((d - b) / D) * c + ((a - c) / D) * d = 1
    field_simp [ne_of_gt hD]
    dsimp [D]
    ring
  let M := max (|a| + |b|) (|c| + |d|)
  obtain ⟨N, hN⟩ := exists_nat_gt M
  let w : ℤ × ℤ := (⌊(N : ℝ) * p 0⌋, ⌊(N : ℝ) * p 1⌋)
  have hcoord0 : |(w.1 : ℝ) - (N : ℝ) * p 0| ≤ 1 := by
    have hlo := Int.floor_le ((N : ℝ) * p 0)
    have hhi := Int.lt_floor_add_one ((N : ℝ) * p 0)
    have hlo' : ((⌊(N : ℝ) * p 0⌋ : ℤ) : ℝ) ≤ (N : ℝ) * p 0 := by exact_mod_cast hlo
    have hhi' : (N : ℝ) * p 0 < ((⌊(N : ℝ) * p 0⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
    change |((⌊(N : ℝ) * p 0⌋ : ℤ) : ℝ) - (N : ℝ) * p 0| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hlo', hhi']
  have hcoord1 : |(w.2 : ℝ) - (N : ℝ) * p 1| ≤ 1 := by
    have hlo := Int.floor_le ((N : ℝ) * p 1)
    have hhi := Int.lt_floor_add_one ((N : ℝ) * p 1)
    have hlo' : ((⌊(N : ℝ) * p 1⌋ : ℤ) : ℝ) ≤ (N : ℝ) * p 1 := by exact_mod_cast hlo
    have hhi' : (N : ℝ) * p 1 < ((⌊(N : ℝ) * p 1⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
    change |((⌊(N : ℝ) * p 1⌋ : ℤ) : ℝ) - (N : ℝ) * p 1| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hlo', hhi']
  have hp0 : p 0 = (d - b) / D := by simp [p]
  have hp1 : p 1 = (a - c) / D := by simp [p]
  have hcombR : p 0 * a + p 1 * b = 1 := by
    rw [hp0, hp1]
    field_simp [ne_of_gt hD]
    dsimp [D]
    ring
  have hcombS : p 0 * c + p 1 * d = 1 := by
    rw [hp0, hp1]
    field_simp [ne_of_gt hD]
    dsimp [D]
    ring
  have hEvalR : r (toPlane w) = a * (w.1 : ℝ) + b * (w.2 : ℝ) := by
    rw [linearMap_toPlane_eval]
    dsimp [a, b]
    ring
  have hEvalS : s (toPlane w) = c * (w.1 : ℝ) + d * (w.2 : ℝ) := by
    rw [linearMap_toPlane_eval]
    dsimp [c, d]
    ring
  have hidentR : a * (w.1 : ℝ) + b * (w.2 : ℝ) - (N : ℝ) =
      a * ((w.1 : ℝ) - (N : ℝ) * p 0) + b * ((w.2 : ℝ) - (N : ℝ) * p 1) := by
    calc
      _ = a * (w.1 : ℝ) + b * (w.2 : ℝ) - (N : ℝ) * 1 := by ring
      _ = a * (w.1 : ℝ) + b * (w.2 : ℝ) -
          (N : ℝ) * (p 0 * a + p 1 * b) := by rw [hcombR]
      _ = _ := by ring
  have hidentS : c * (w.1 : ℝ) + d * (w.2 : ℝ) - (N : ℝ) =
      c * ((w.1 : ℝ) - (N : ℝ) * p 0) + d * ((w.2 : ℝ) - (N : ℝ) * p 1) := by
    calc
      _ = c * (w.1 : ℝ) + d * (w.2 : ℝ) - (N : ℝ) * 1 := by ring
      _ = c * (w.1 : ℝ) + d * (w.2 : ℝ) -
          (N : ℝ) * (p 0 * c + p 1 * d) := by rw [hcombS]
      _ = _ := by ring
  have herrorR : |r (toPlane w) - (N : ℝ)| ≤ |a| + |b| := by
    calc
      |r (toPlane w) - (N : ℝ)| =
          |a * (w.1 : ℝ) + b * (w.2 : ℝ) - (N : ℝ)| := by rw [hEvalR]
      _ = |a * ((w.1 : ℝ) - (N : ℝ) * p 0) +
          b * ((w.2 : ℝ) - (N : ℝ) * p 1)| := by rw [hidentR]
      _ ≤ |a * ((w.1 : ℝ) - (N : ℝ) * p 0)| +
          |b * ((w.2 : ℝ) - (N : ℝ) * p 1)| := abs_add_le _ _
      _ = |a| * |(w.1 : ℝ) - (N : ℝ) * p 0| +
          |b| * |(w.2 : ℝ) - (N : ℝ) * p 1| := by rw [abs_mul, abs_mul]
      _ ≤ |a| + |b| := by
        calc
          _ ≤ |a| * 1 + |b| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hcoord0 (abs_nonneg a))
            (mul_le_mul_of_nonneg_left hcoord1 (abs_nonneg b))
          _ = |a| + |b| := by ring
  have herrorS : |s (toPlane w) - (N : ℝ)| ≤ |c| + |d| := by
    calc
      |s (toPlane w) - (N : ℝ)| =
          |c * (w.1 : ℝ) + d * (w.2 : ℝ) - (N : ℝ)| := by rw [hEvalS]
      _ = |c * ((w.1 : ℝ) - (N : ℝ) * p 0) +
          d * ((w.2 : ℝ) - (N : ℝ) * p 1)| := by rw [hidentS]
      _ ≤ |c * ((w.1 : ℝ) - (N : ℝ) * p 0)| +
          |d * ((w.2 : ℝ) - (N : ℝ) * p 1)| := abs_add_le _ _
      _ = |c| * |(w.1 : ℝ) - (N : ℝ) * p 0| +
          |d| * |(w.2 : ℝ) - (N : ℝ) * p 1| := by rw [abs_mul, abs_mul]
      _ ≤ |c| + |d| := by
        calc
          _ ≤ |c| * 1 + |d| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hcoord0 (abs_nonneg c))
            (mul_le_mul_of_nonneg_left hcoord1 (abs_nonneg d))
          _ = |c| + |d| := by ring
  refine ⟨w, ?_, ?_⟩
  · have hMA : |a| + |b| ≤ M := le_max_left _ _
    have hMN : M < (N : ℝ) := by exact_mod_cast hN
    have hlow := (abs_le.mp herrorR).1
    linarith
  · have hMB : |c| + |d| ≤ M := le_max_right _ _
    have hMN : M < (N : ℝ) := by exact_mod_cast hN
    have hlow := (abs_le.mp herrorS).1
    linarith

/-- Along a lattice direction on which a slope is positive, its Busemann increments from any fixed
root are eventually positive. -/
theorem eventually_busemann_pos_along_lattice_ray {ω : Config} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    {g : ℕ → ℤ × ℤ} {t : Plane →L[ℝ] ℝ} (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - t (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {w : ℤ × ℤ} (hw : 0 < t (toPlane w)) (x : ℤ × ℤ) :
    ∀ᶠ n : ℕ in atTop, 0 < B x (x + n • w) := by
  let q := t (toPlane w)
  let m := ‖toPlane w‖
  let ε := q / (2 * (m + 1))
  have hε : 0 < ε := by
    dsimp [ε, q, m]
    positivity
  have hfrac : m / (2 * (m + 1)) < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    dsimp [m]
    nlinarith [norm_nonneg (toPlane w)]
  have hεm : ε * m < q / 2 := by
    dsimp [ε, q]
    calc
      t (toPlane w) / (2 * (m + 1)) * m =
          t (toPlane w) * (m / (2 * (m + 1))) := by field_simp
      _ < t (toPlane w) * ((1 : ℝ) / 2) := mul_lt_mul_of_pos_left hfrac hw
      _ = t (toPlane w) / 2 := by ring
  have ha : 0 < q - ε * m := by dsimp [q]; linarith
  obtain ⟨K, hK0, hK⟩ := R418.exists_bound_of_tendsto hlin hε
  let C := B 0 x + ε * ‖toPlane x‖ + K - t (toPlane x)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C / (q - ε * m)))
  have hNC : C < (N : ℝ) * (q - ε * m) := by
    have hmax : C / (q - ε * m) ≤ max 0 (C / (q - ε * m)) := le_max_right _ _
    have hmul := mul_lt_mul_of_pos_right hN ha
    have hC : C = (C / (q - ε * m)) * (q - ε * m) := by field_simp [ne_of_gt ha]
    rw [hC]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmax ha.le) hmul
  filter_upwards [eventually_ge_atTop N] with n hn
  let y := x + n • w
  have hplane : toPlane y = toPlane x + (n : ℝ) • toPlane w := by
    dsimp [y]
    rw [R418.toPlane_add, Shape.toPlane_nsmul]
  have htime : t (toPlane y) = t (toPlane x) + (n : ℝ) * q := by
    rw [hplane, map_add, map_smul, smul_eq_mul]
  have hnorm : ‖toPlane y‖ ≤ ‖toPlane x‖ + (n : ℝ) * m := by
    rw [hplane]
    calc
      ‖toPlane x + (n : ℝ) • toPlane w‖ ≤ ‖toPlane x‖ + ‖(n : ℝ) • toPlane w‖ := norm_add_le _ _
      _ = ‖toPlane x‖ + (n : ℝ) * m := by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have herr := (abs_le.mp (hK y)).1
  have hlinearLower : t (toPlane y) - (ε * ‖toPlane y‖ + K) - B 0 x ≤ B x y := by
    have hadd := R418.isBusemann_add hB 0 x y
    linarith [herr]
  have hepsnorm : ε * ‖toPlane y‖ ≤ ε * (‖toPlane x‖ + (n : ℝ) * m) :=
    mul_le_mul_of_nonneg_left hnorm hε.le
  have hlower : (n : ℝ) * (q - ε * m) - C ≤ B x y := by
    dsimp [C, q, y] at *
    rw [htime] at hlinearLower
    nlinarith [hlinearLower, hepsnorm]
  have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnlarge : C < (n : ℝ) * (q - ε * m) := by
    exact lt_of_lt_of_le hNC (mul_le_mul_of_nonneg_right hNle ha.le)
  linarith [hlower, hnlarge]

/-- A negative directional slope gives eventually negative Busemann increments. -/
theorem eventually_busemann_neg_along_lattice_ray {ω : Config} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    {g : ℕ → ℤ × ℤ} {t : Plane →L[ℝ] ℝ} (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - t (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {w : ℤ × ℤ} (hw : t (toPlane w) < 0) (x : ℤ × ℤ) :
    ∀ᶠ n : ℕ in atTop, B x (x + n • w) < 0 := by
  let p := -t (toPlane w)
  let m := ‖toPlane w‖
  let ε := p / (2 * (m + 1))
  let d := -(t (toPlane w) + ε * m)
  have hp : 0 < p := by dsimp [p]; linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hfrac : m / (2 * (m + 1)) < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    dsimp [m]
    nlinarith [norm_nonneg (toPlane w)]
  have hεm : ε * m < p / 2 := by
    dsimp [ε]
    calc
      p / (2 * (m + 1)) * m = p * (m / (2 * (m + 1))) := by field_simp
      _ < p * ((1 : ℝ) / 2) := mul_lt_mul_of_pos_left hfrac hp
      _ = p / 2 := by ring
  have hd : 0 < d := by
    dsimp [d, p] at hεm ⊢
    linarith
  obtain ⟨K, hK0, hK⟩ := R418.exists_bound_of_tendsto hlin hε
  let C := t (toPlane x) + ε * ‖toPlane x‖ + K - B 0 x
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C / d))
  have hNC : C < (N : ℝ) * d := by
    have hmax : C / d ≤ max 0 (C / d) := le_max_right _ _
    have hmul := mul_lt_mul_of_pos_right hN hd
    have hC : C = (C / d) * d := (div_mul_cancel₀ C (ne_of_gt hd)).symm
    rw [hC]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmax hd.le) hmul
  filter_upwards [eventually_ge_atTop N] with n hn
  let y := x + n • w
  have hplane : toPlane y = toPlane x + (n : ℝ) • toPlane w := by
    dsimp [y]
    rw [R418.toPlane_add, Shape.toPlane_nsmul]
  have htime : t (toPlane y) = t (toPlane x) + (n : ℝ) * t (toPlane w) := by
    rw [hplane, map_add, map_smul, smul_eq_mul]
  have hnorm : ‖toPlane y‖ ≤ ‖toPlane x‖ + (n : ℝ) * m := by
    rw [hplane]
    calc
      ‖toPlane x + (n : ℝ) • toPlane w‖ ≤ ‖toPlane x‖ + ‖(n : ℝ) • toPlane w‖ := norm_add_le _ _
      _ = ‖toPlane x‖ + (n : ℝ) * m := by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have herr := (abs_le.mp (hK y)).2
  have hlinearUpper : B x y ≤ t (toPlane y) + ε * ‖toPlane y‖ + K - B 0 x := by
    have hadd := R418.isBusemann_add hB 0 x y
    linarith [herr]
  have hepsnorm : ε * ‖toPlane y‖ ≤ ε * (‖toPlane x‖ + (n : ℝ) * m) :=
    mul_le_mul_of_nonneg_left hnorm hε.le
  have hupper : B x y ≤ C + (n : ℝ) * (t (toPlane w) + ε * m) := by
    dsimp [C, y] at *
    rw [htime] at hlinearUpper
    nlinarith [hlinearUpper, hepsnorm]
  have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnlarge : C < (n : ℝ) * d :=
    lt_of_lt_of_le hNC (mul_le_mul_of_nonneg_right hNle hd.le)
  have hnegative : C + (n : ℝ) * (t (toPlane w) + ε * m) < 0 := by linarith
  exact lt_of_le_of_lt hupper hnegative

end AhlbergHoffman.A2.PartC
