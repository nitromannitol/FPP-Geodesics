/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.A2.PartC.Barrier.SlopeTopology
public import AhlbergHoffman.A2.Surface.IsGap

/-! # Normal directions and the circle of supporting functionals -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

noncomputable def sphereCircle : Metric.sphere (0 : Plane) 1 ≃ₜ Circle where
  toFun v := directionCircle v
  invFun z := ⟨planeOfCircle z, mem_sphere_zero_iff_norm.mpr (norm_planeOfCircle z)⟩
  left_inv v := Subtype.ext (planeOfCircle_directionCircle (mem_sphere_zero_iff_norm.mp v.2))
  right_inv z := directionCircle_planeOfCircle z
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro v
    apply (continuousAt_directionCircle ?_).comp continuous_subtype_val.continuousAt
    intro hzero
    have hnorm := mem_sphere_zero_iff_norm.mp v.2
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  continuous_invFun := continuous_planeOfCircle.subtype_mk _

noncomputable def supportingCircle (μ : PlaneNorm) :
    {r : Plane →L[ℝ] ℝ | IsSupporting μ r} ≃ₜ Circle :=
  (Convex.supportingHomeomorph μ.2).trans sphereCircle

theorem grad_apply_zero (r : Plane →L[ℝ] ℝ) :
    Convex.grad r 0 = r (toPlane (1, 0)) := by
  have h := Convex.inner_grad r (toPlane (1, 0))
  simpa [Convex.inner_eq, toPlane] using h

theorem grad_apply_one (r : Plane →L[ℝ] ℝ) :
    Convex.grad r 1 = r (toPlane (0, 1)) := by
  have h := Convex.inner_grad r (toPlane (0, 1))
  simpa [Convex.inner_eq, toPlane] using h

theorem supportingCircle_arg (μ : PlaneNorm)
    (r : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) :
    (supportingCircle μ r : ℂ).arg =
      (⟨r.1 (toPlane (1, 0)), r.1 (toPlane (0, 1))⟩ : ℂ).arg := by
  change (directionCircle ((Convex.supportingHomeomorph (μ := μ.1) μ.2)
    ⟨r.1, r.2⟩) : ℂ).arg = _
  rw [Convex.supportingHomeomorph_apply]
  rw [directionCircle, Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)]
  rw [complexOfPlane.map_smul, Complex.real_smul, Complex.arg_real_mul _
    (inv_pos.mpr (norm_pos_iff.mpr (Convex.grad_ne_zero (Convex.IsSupporting.ne_zero r.2))))]
  rw [complexOfPlane_apply, grad_apply_zero, grad_apply_one]

theorem normalComplex_ne_zero {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    (⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩ : ℂ) ≠ 0 := by
  rw [← grad_apply_zero, ← grad_apply_one, ← complexOfPlane_apply]
  intro he
  exact Convex.grad_ne_zero (Convex.IsSupporting.ne_zero hr)
    (complexOfPlane.injective (he.trans complexOfPlane.map_zero.symm))

theorem supportingCircle_slopeCCW_iff (μ : PlaneNorm)
    (a b c : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) :
    ArgCCW (supportingCircle μ a) (supportingCircle μ b) (supportingCircle μ c) ↔
      SlopeCCW a.1 b.1 c.1 := by
  constructor
  · intro h
    refine ⟨normalComplex_ne_zero a.2, normalComplex_ne_zero b.2,
      normalComplex_ne_zero c.2, ?_⟩
    simpa only [supportingCircle_arg] using h.2.2.2
  · intro h
    refine ⟨(supportingCircle μ a).coe_ne_zero, (supportingCircle μ b).coe_ne_zero,
      (supportingCircle μ c).coe_ne_zero, ?_⟩
    simpa only [supportingCircle_arg] using h.2.2.2

theorem supportingCircle_coe (μ : PlaneNorm)
    (r : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) :
    (supportingCircle μ r : ℂ) = ‖Convex.grad r.1‖⁻¹ • complexOfPlane (Convex.grad r.1) := by
  let v := Convex.supportingHomeomorph (μ := μ.1) μ.2 ⟨r.1, r.2⟩
  have hn : ‖(v : Plane)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have he := congrArg complexOfPlane (planeOfCircle_directionCircle hn)
  change (supportingCircle μ r : ℂ) = _
  calc
    (supportingCircle μ r : ℂ) = complexOfPlane (v : Plane) := by
      change (directionCircle (v : Plane) : ℂ) = complexOfPlane (v : Plane)
      simpa only [planeOfCircle, LinearIsometryEquiv.apply_symm_apply] using he
    _ = ‖Convex.grad r.1‖⁻¹ • complexOfPlane (Convex.grad r.1) := by
      rw [show (v : Plane) = ‖Convex.grad r.1‖⁻¹ • Convex.grad r.1 from
        Convex.supportingHomeomorph_apply (μ := μ.1) μ.2 ⟨r.1, r.2⟩,
        complexOfPlane.map_smul]

theorem supportingCircle_neg (μ : PlaneNorm)
    (r : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) (hneg : IsSupporting μ (-r.1)) :
    supportingCircle μ ⟨-r.1, hneg⟩ = -supportingCircle μ r := by
  have hgrad : Convex.grad (-r.1) = -Convex.grad r.1 := by
    ext i
    fin_cases i
    · change Convex.grad (-r.1) 0 = -Convex.grad r.1 0
      rw [grad_apply_zero, grad_apply_zero, neg_apply]
    · change Convex.grad (-r.1) 1 = -Convex.grad r.1 1
      rw [grad_apply_one, grad_apply_one, neg_apply]
  apply Subtype.ext
  simp only [supportingCircle_coe, hgrad, norm_neg, map_neg, smul_neg, Circle.coe_neg]

theorem angleDiff_neg (p : Circle) : Circle.angleDiff p (-p) = Real.pi := by
  have he : Circle.exp Real.pi * p = -p := by
    apply Subtype.ext
    simp only [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I,
      Circle.coe_neg, neg_one_mul]
  have hh := angleDiff_exp_mul p (t := Real.pi)
    ⟨Real.pi_pos.le, by linarith only [Real.pi_pos]⟩
  rwa [he] at hh

theorem argCCW_of_angleDiff_pi_le {p q s : Circle}
    (hq : ArgCCW p q (-p)) (hs : Real.pi ≤ Circle.angleDiff p s) : ArgCCW q s p := by
  have hqa := (argCCW_iff_angleDiff (p := p) (s := q) (q := -p)).mp hq
  rw [angleDiff_neg] at hqa
  exact (argCCW_iff_angleDiff.mpr ⟨hqa.1, hqa.2.trans_le hs⟩).rotate

/-- A closed set of supporting functionals containing `r` and `-r` either approaches `r`
monotonically from the clockwise side or has a complementary gap ending at `r`. -/
theorem exists_clockwise_slopes_or_isGap (μ : PlaneNorm)
    {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ a ∈ D, IsSupporting μ a) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ D) (hneg : -r ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ, (∀ n, s n ∈ D) ∧
      (∀ n, SlopeCCW (s n) (s (n + 1)) r) ∧ Tendsto s atTop (𝓝 r) ∧
      (∀ n q, q ∈ D → SlopeCCW r q (-r) → SlopeCCW q (s n) r) ∧
      ∀ n, SlopeCCW r (-r) (s (n + 1))) ∨
    ∃ a : Plane →L[ℝ] ℝ, IsGap D a r ∧
      ∀ q, q ∈ D → SlopeCCW r q (-r) → SlopeCCW q a r := by
  let e := supportingCircle μ
  let p := e ⟨r, hDs r hr⟩
  let K : Set Circle := {q | (e.symm q).1 ∈ D}
  have hf : Continuous (fun q : Circle => (e.symm q).1) :=
    continuous_subtype_val.comp e.symm.continuous
  have hK : IsClosed K := hDc.preimage hf
  have hnegative : e ⟨-r, hDs (-r) hneg⟩ = -p :=
    supportingCircle_neg μ ⟨r, hDs r hr⟩ (hDs (-r) hneg)
  have hnegK : -p ∈ K := by
    change (e.symm (-p)).1 ∈ D
    rw [← hnegative, e.symm_apply_apply]
    exact hneg
  have haway (z : Circle) (hz : Real.pi ≤ Circle.angleDiff p z)
      (q : Plane →L[ℝ] ℝ) (hqD : q ∈ D) (hq : SlopeCCW r q (-r)) :
      SlopeCCW q (e.symm z).1 r := by
    have hqc := (supportingCircle_slopeCCW_iff μ ⟨r, hDs r hr⟩
      ⟨q, hDs q hqD⟩ ⟨-r, hDs (-r) hneg⟩).mpr hq
    change ArgCCW p (e ⟨q, hDs q hqD⟩) (e ⟨-r, hDs (-r) hneg⟩) at hqc
    rw [hnegative] at hqc
    have hh := argCCW_of_angleDiff_pi_le hqc hz
    apply (supportingCircle_slopeCCW_iff μ ⟨q, hDs q hqD⟩ (e.symm z) ⟨r, hDs r hr⟩).mp
    change ArgCCW (e ⟨q, hDs q hqD⟩) (e (e.symm z)) p
    rw [e.apply_symm_apply]
    exact hh
  rcases exists_clockwise_sequence_or_gap hK hnegK with
    ⟨s, hs, hmono, hhalf, hlim⟩ | ⟨a, ha, hne, hhalf, hgap⟩
  · let t : ℕ → Plane →L[ℝ] ℝ := fun n => (e.symm (s n)).1
    refine Or.inl ⟨t, hs, ?_, ?_, fun n => haway (s n) (hhalf n), ?_⟩
    · intro n
      apply (supportingCircle_slopeCCW_iff μ (e.symm (s n))
        (e.symm (s (n + 1))) ⟨r, hDs r hr⟩).mp
      change ArgCCW (e (e.symm (s n))) (e (e.symm (s (n + 1)))) p
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hmono n
    · have htlim := ((continuous_subtype_val.comp e.symm.continuous).tendsto p).comp hlim
      change Tendsto t atTop (𝓝 (e.symm p).1) at htlim
      have hrinv : e.symm p = ⟨r, hDs r hr⟩ := e.symm_apply_apply _
      rw [hrinv] at htlim
      exact htlim
    · intro n
      have hstep := (argCCW_iff_angleDiff (p := p) (s := s n) (q := s (n + 1))).mp
        (hmono n).rotate.rotate
      have hpi : Real.pi < Circle.angleDiff p (s (n + 1)) := (hhalf n).trans_lt hstep.2
      have hext : ArgCCW p (-p) (s (n + 1)) :=
        (argCCW_iff_angleDiff (p := p) (s := -p) (q := s (n + 1))).mpr
          ⟨by rw [angleDiff_neg]; exact Real.pi_pos, by rwa [angleDiff_neg]⟩
      apply (supportingCircle_slopeCCW_iff μ ⟨r, hDs r hr⟩
        ⟨-r, hDs (-r) hneg⟩ (e.symm (s (n + 1)))).mp
      change ArgCCW p (e ⟨-r, hDs (-r) hneg⟩) (e (e.symm (s (n + 1))))
      rw [hnegative, e.apply_symm_apply]
      exact hext
  · refine Or.inr ⟨(e.symm a).1, ⟨ha, hr, ?_, ?_⟩, haway a hhalf⟩
    · intro heq
      apply hne
      have hsub : e.symm a = ⟨r, hDs r hr⟩ := Subtype.ext heq
      exact (e.apply_symm_apply a).symm.trans (congrArg e hsub)
    · intro q hq horder
      apply hgap (e ⟨q, hDs q hq⟩)
      · change (e.symm (e ⟨q, hDs q hq⟩)).1 ∈ D
        simpa only [Homeomorph.symm_apply_apply] using hq
      · have hh := (supportingCircle_slopeCCW_iff μ (e.symm a)
          ⟨q, hDs q hq⟩ ⟨r, hDs r hr⟩).mpr horder
        change ArgCCW (e (e.symm a)) (e ⟨q, hDs q hq⟩) p at hh
        rw [e.apply_symm_apply] at hh
        exact hh

end AhlbergHoffman.A2.PartC.Barrier
