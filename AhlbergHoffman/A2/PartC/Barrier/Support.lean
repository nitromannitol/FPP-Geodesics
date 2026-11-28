/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.A2.PartC.Barrier.Angles

/-! # Supporting functionals used by the outer barriers

The supporting set at a boundary point is convex. A strict midpoint of two distinct supports
is in its relative interior as defined by `supportInterior`. A unit direction is in a
support's contact arc exactly when the support norms its normalized boundary point.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

theorem convex_supportSet (μ : PlaneNorm) {p : Plane} (hp : μ.1 p = 1) :
    Convex ℝ (supportSet μ p) := by
  intro a ha b hb s t hs ht hst
  have ha' := (mem_supportSet.mp ha).1
  have hb' := (mem_supportSet.mp hb).1
  have hap := (mem_supportSet.mp ha).2
  have hbp := (mem_supportSet.mp hb).2
  have hpval : (s • a + t • b) p = 1 := by
    simp only [add_apply, smul_apply,
      smul_eq_mul, hap, hbp, mul_one]
    exact hst
  refine mem_supportSet.mpr ⟨⟨p, hp, hpval, ?_⟩, hpval⟩
  intro q hq
  obtain ⟨_, _, _, hqa⟩ := ha'
  obtain ⟨_, _, _, hqb⟩ := hb'
  have hsa := mul_le_mul_of_nonneg_left (hqa q hq) hs
  have htb := mul_le_mul_of_nonneg_left (hqb q hq) ht
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith only [hsa, htb, hst]

/-- Distinct supporting functionals have a midpoint in `supportInterior`. -/
theorem midpoint_mem_supportInterior {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {a b : Plane →L[ℝ] ℝ} (ha : a ∈ supportSet μ p) (hb : b ∈ supportSet μ p)
    (hne : a ≠ b) : midpoint ℝ a b ∈ supportInterior μ p := by
  refine ⟨(convex_supportSet μ hp).midpoint_mem ha hb, ?_⟩
  intro h
  obtain ⟨haeq, hbeq⟩ := (mem_extremePoints.mp h).2 a ha b hb (midpoint_mem_openSegment a b)
  exact hne (haeq.trans hbeq.symm)

theorem mem_contactArc_iff_mem_supportSet {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) {w : Plane} (hw : ‖w‖ = 1) :
    w ∈ contactArc μ r ↔ r ∈ supportSet μ ((μ.1 w)⁻¹ • w) := by
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, norm_zero] at hw
    norm_num at hw
  have hμpos := Convex.pos_of_ne_zero μ.2 hw0
  constructor
  · intro h
    refine mem_supportSet.mpr ⟨hr, ?_⟩
    rw [map_smul, smul_eq_mul, ← h.2, inv_mul_cancel₀ hμpos.ne']
  · intro h
    refine ⟨hw, ?_⟩
    have hp := (mem_supportSet.mp h).2
    rw [map_smul, smul_eq_mul] at hp
    have he := congrArg (fun x : ℝ => μ.1 w * x) hp
    rw [← mul_assoc, mul_inv_cancel₀ hμpos.ne', one_mul, mul_one] at he
    exact he.symm

/-- A support outside the supporting set at `w / μ(w)` cannot have `w` in its contact arc. -/
theorem not_mem_contactArc_of_not_mem_supportSet {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) {w : Plane} (hw : ‖w‖ = 1)
    (hrp : r ∉ supportSet μ ((μ.1 w)⁻¹ • w)) : w ∉ contactArc μ r :=
  fun h => hrp ((mem_contactArc_iff_mem_supportSet hr hw).mp h)

private noncomputable def slopeComplex (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

private theorem re_mul_slopeComplex (r : Plane →L[ℝ] ℝ) (p : Plane) :
    ((⟨p 0, -p 1⟩ : ℂ) * slopeComplex r).re = r p := by
  have hexpand : p = p 0 • toPlane (1, 0) + p 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  conv_rhs => rw [hexpand]
  simp only [map_add, map_smul, smul_eq_mul, slopeComplex, Complex.mul_re]
  ring

private theorem slopeComplex_midpoint (a b : Plane →L[ℝ] ℝ) :
    slopeComplex (midpoint ℝ a b) = (1 / 2 : ℝ) • (slopeComplex a + slopeComplex b) := by
  apply Complex.ext <;> simp [slopeComplex, midpoint_eq_smul_add, smul_apply, add_apply]

/-- The orientation of the supporting interior puts the negative of the clockwise endpoint
strictly outside the corner interval. This proves the slope-order premise required by the
comparison of the order of ends with the order of slopes. -/
theorem slopeCCW_neg_of_supportInterior_orientation {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {a b : Plane →L[ℝ] ℝ}
    (ha : a ∈ supportSet μ p) (hb : b ∈ supportSet μ p) (hne : a ≠ b)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW a r b) : SlopeCCW b (-a) a := by
  let c : ℂ := ⟨p 0, -p 1⟩
  have haRe : (c * slopeComplex a).re = 1 :=
    (re_mul_slopeComplex a p).trans (mem_supportSet.mp ha).2
  have hbRe : (c * slopeComplex b).re = 1 :=
    (re_mul_slopeComplex b p).trans (mem_supportSet.mp hb).2
  have hmid := horient _ (midpoint_mem_supportInterior hp ha hb hne)
  change ArgCCW (slopeComplex a) (slopeComplex (midpoint ℝ a b)) (slopeComplex b) at hmid
  have hc : c ≠ 0 := by
    intro he
    simp only [he, zero_mul, Complex.zero_re, zero_ne_one] at haRe
  have hrot := (argCCW_mul_left_iff hc hmid.1 hmid.2.1 hmid.2.2.1).mpr hmid
  rw [slopeComplex_midpoint, mul_smul_comm, mul_add] at hrot
  have hout := argCCW_neg_of_re_one haRe hbRe hrot
  rw [← mul_neg] at hout
  have hbase := (argCCW_mul_left_iff hc hmid.2.2.1 (neg_ne_zero.mpr hmid.1) hmid.1).mp hout
  have hneg : slopeComplex (-a) = -slopeComplex a := by
    apply Complex.ext <;> simp only [slopeComplex, neg_apply,
      Complex.neg_re, Complex.neg_im]
  change ArgCCW (slopeComplex b) (slopeComplex (-a)) (slopeComplex a)
  rw [hneg]
  exact hbase

end AhlbergHoffman.A2.PartC.Barrier
