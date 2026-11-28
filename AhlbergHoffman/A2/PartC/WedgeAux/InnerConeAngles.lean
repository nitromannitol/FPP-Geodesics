/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Cone
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Open angular neighborhoods with connected complements -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC

namespace InnerCone

local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

noncomputable def complexOfPlane : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem complexOfPlane_apply (v : Plane) :
    complexOfPlane v = (⟨v 0, v 1⟩ : ℂ) := by
  simp only [complexOfPlane, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.mk_eq_add_mul_I]

noncomputable def planeOfCircle (z : Circle) : Plane := complexOfPlane.symm z

theorem continuous_planeOfCircle : Continuous planeOfCircle :=
  complexOfPlane.symm.continuous.comp continuous_subtype_val

theorem norm_planeOfCircle (z : Circle) : ‖planeOfCircle z‖ = 1 := by
  rw [planeOfCircle, complexOfPlane.symm.norm_map, Circle.norm_coe]

noncomputable def directionCircle (v : Plane) : Circle := Circle.exp (complexOfPlane v).arg

theorem continuousAt_directionCircle {v : Plane} (hv : v ≠ 0) :
    ContinuousAt directionCircle v := by
  have hne : complexOfPlane v ≠ 0 := fun h =>
    hv (complexOfPlane.injective (h.trans complexOfPlane.map_zero.symm))
  exact AddCircle.homeomorphCircle'.continuous.continuousAt.comp
    ((Complex.continuousAt_arg_coe_angle hne).comp complexOfPlane.continuous.continuousAt)

theorem directionCircle_planeOfCircle (z : Circle) : directionCircle (planeOfCircle z) = z := by
  simp only [directionCircle, planeOfCircle, LinearIsometryEquiv.apply_symm_apply, Circle.exp_arg]

theorem planeOfCircle_directionCircle {v : Plane} (hv : ‖v‖ = 1) :
    planeOfCircle (directionCircle v) = v := by
  apply complexOfPlane.injective
  simp only [planeOfCircle, LinearIsometryEquiv.apply_symm_apply, directionCircle, Circle.coe_exp]
  have hn : ‖complexOfPlane v‖ = 1 := by rw [complexOfPlane.norm_map, hv]
  have he := Complex.norm_mul_exp_arg_mul_I (complexOfPlane v)
  simpa only [hn, Complex.ofReal_one, one_mul] using he

theorem angleDiff_coe (p q : Circle) :
    (Circle.angleDiff p q : Real.Angle) = (q.val.arg : Real.Angle) - (p.val.arg : Real.Angle) := by
  unfold Circle.angleDiff
  split_ifs
  · rfl
  · rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]

theorem angleDiff_eq_equivIco (p q : Circle) :
    Circle.angleDiff p q =
      (AddCircle.equivIco (2 * Real.pi) 0
        ((q.val.arg : Real.Angle) - (p.val.arg : Real.Angle)) : ℝ) := by
  rw [← angleDiff_coe]
  exact (AddCircle.equivIco_coe_of_mem
    (show Circle.angleDiff p q ∈ Ico 0 (0 + 2 * Real.pi) from
      ⟨Circle.angleDiff_nonneg p q, by simpa only [zero_add] using Circle.angleDiff_lt_two_pi p q⟩)).symm

theorem continuousAt_angleDiff (p q : Circle) (hq : q ≠ p) :
    ContinuousAt (Circle.angleDiff p) q := by
  have hne : (q.val.arg : Real.Angle) - (p.val.arg : Real.Angle) ≠ 0 := by
    intro he
    have he' : AddCircle.homeomorphCircle'.symm q = AddCircle.homeomorphCircle'.symm p :=
      sub_eq_zero.mp he
    exact hq (AddCircle.homeomorphCircle'.symm.injective he')
  have he : Circle.angleDiff p = fun q =>
      (AddCircle.equivIco (2 * Real.pi) 0
        ((q.val.arg : Real.Angle) - (p.val.arg : Real.Angle)) : ℝ) :=
    funext (angleDiff_eq_equivIco p)
  rw [he]
  have hd : ContinuousAt (fun z : Circle =>
      (z.val.arg : Real.Angle) - (p.val.arg : Real.Angle)) q :=
    AddCircle.homeomorphCircle'.symm.continuous.continuousAt.sub continuousAt_const
  have hi := (AddCircle.continuousAt_equivIco (2 * Real.pi) 0 hne).comp
    (f := fun z : Circle => (z.val.arg : Real.Angle) - (p.val.arg : Real.Angle)) (x := q) hd
  exact continuousAt_subtype_val.comp
    (f := fun z : Circle => AddCircle.equivIco (2 * Real.pi) 0
      ((z.val.arg : Real.Angle) - (p.val.arg : Real.Angle))) (x := q) hi

theorem argCCW_iff_angleDiff {p s q : Circle} :
    ArgCCW p s q ↔ 0 < Circle.angleDiff p s ∧ Circle.angleDiff p s < Circle.angleDiff p q := by
  rw [ArgCCW, and_iff_right p.coe_ne_zero, and_iff_right s.coe_ne_zero,
    and_iff_right q.coe_ne_zero]
  simp only [Circle.angleDiff]
  have hp := Complex.neg_pi_lt_arg (p : ℂ)
  have hs := Complex.neg_pi_lt_arg (s : ℂ)
  have hq := Complex.neg_pi_lt_arg (q : ℂ)
  have hp' := Complex.arg_le_pi (p : ℂ)
  have hs' := Complex.arg_le_pi (s : ℂ)
  have hq' := Complex.arg_le_pi (q : ℂ)
  split_ifs <;> constructor <;> intro h
  all_goals first | (rcases h with h | h | h <;> constructor <;> linarith) |
    (rcases h with ⟨h1, h2⟩; first | (left; constructor <;> linarith) |
      (right; left; constructor <;> linarith) | (right; right; constructor <;> linarith))

theorem angleDiff_exp_mul (p : Circle) {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) :
    Circle.angleDiff p (Circle.exp t * p) = t := by
  apply Circle.exp_injOn_Ico (by simp only [sub_zero]; exact le_rfl)
    ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩ ht
  exact mul_right_cancel (Circle.exp_angleDiff_mul (x := p) (y := Circle.exp t * p))

def circleArc (p : Circle) (l u : ℝ) : Set Circle :=
  {q | q ≠ p ∧ l < Circle.angleDiff p q ∧ Circle.angleDiff p q < u}

theorem isOpen_circleArc (p : Circle) (l u : ℝ) : IsOpen (circleArc p l u) := by
  have hc : ContinuousOn (Circle.angleDiff p) {p}ᶜ := fun q hq =>
    (continuousAt_angleDiff p q hq).continuousWithinAt
  exact hc.isOpen_inter_preimage isClosed_singleton.isOpen_compl isOpen_Ioo

theorem compl_circleArc (p : Circle) {l u : ℝ} (hl : 0 < l) (hlu : l < u)
    (hu : u < 2 * Real.pi) :
    (circleArc p l u)ᶜ = (fun t => Circle.exp t * p) '' Icc u (l + 2 * Real.pi) := by
  ext q
  have hd0 := Circle.angleDiff_nonneg p q
  have hd2 := Circle.angleDiff_lt_two_pi p q
  constructor
  · intro hq
    have hout : Circle.angleDiff p q ≤ l ∨ u ≤ Circle.angleDiff p q := by
      by_contra h
      simp only [not_or, not_le] at h
      apply hq
      refine ⟨?_, h.1, h.2⟩
      intro he
      have hz : Circle.angleDiff p q = 0 := by simp only [he, Circle.angleDiff, le_refl, ↓reduceIte, sub_self]
      linarith
    rcases hout with hlo | hhi
    · refine ⟨Circle.angleDiff p q + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only
      rw [Circle.exp_add_two_pi, Circle.exp_angleDiff_mul]
    · exact ⟨Circle.angleDiff p q, ⟨hhi, by linarith⟩, Circle.exp_angleDiff_mul⟩
  · rintro ⟨t, ⟨htu, htl⟩, rfl⟩ hq
    by_cases ht : t < 2 * Real.pi
    · have hd := angleDiff_exp_mul p (t := t) ⟨by linarith, ht⟩
      have hlt := hq.2.2
      rw [hd] at hlt
      linarith
    · have hd := angleDiff_exp_mul p (t := t - 2 * Real.pi)
        ⟨by linarith, by linarith⟩
      rw [Circle.exp_sub_two_pi] at hd
      have hgt := hq.2.1
      rw [hd] at hgt
      linarith

theorem isConnected_compl_circleArc (p : Circle) {l u : ℝ} (hl : 0 < l)
    (hlu : l < u) (hu : u < 2 * Real.pi) : IsConnected (circleArc p l u)ᶜ := by
  rw [compl_circleArc p hl hlu hu]
  exact (isConnected_Icc (by linarith : u ≤ l + 2 * Real.pi)).image _
    (Circle.exp.continuous.mul continuous_const).continuousOn

theorem notMem_closure_circleArc (p q : Circle) {l u : ℝ} (hl : 0 < l)
    (hu : u < 2 * Real.pi) (hq : Circle.angleDiff p q < l ∨ u < Circle.angleDiff p q) :
    q ∉ closure (circleArc p l u) := by
  let T := (fun t => Circle.exp t * p) '' Icc l u
  have hT : IsClosed T := (isCompact_Icc.image (Circle.exp.continuous.mul continuous_const)).isClosed
  have hsub : circleArc p l u ⊆ T := by
    intro s hs
    exact ⟨Circle.angleDiff p s, ⟨hs.2.1.le, hs.2.2.le⟩, Circle.exp_angleDiff_mul⟩
  intro hmem
  obtain ⟨t, ht, he⟩ := hT.closure_subset_iff.mpr hsub hmem
  dsimp only at he
  have hd := angleDiff_exp_mul p (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [he] at hd
  rcases hq with hq | hq <;> linarith [ht.1, ht.2]

end InnerCone

end AhlbergHoffman.A2.PartC
