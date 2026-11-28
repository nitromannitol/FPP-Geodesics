/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.SupportingCircle

/-! # The counterclockwise sequence-or-gap alternative -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

theorem argCCW_inv_iff {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ArgCCW a⁻¹ b⁻¹ c⁻¹ ↔ ArgCCW c b a := by
  have hargs :
      (((if a.arg = Real.pi then Real.pi else -a.arg) <
          (if b.arg = Real.pi then Real.pi else -b.arg) ∧
        (if b.arg = Real.pi then Real.pi else -b.arg) <
          (if c.arg = Real.pi then Real.pi else -c.arg)) ∨
       ((if b.arg = Real.pi then Real.pi else -b.arg) <
          (if c.arg = Real.pi then Real.pi else -c.arg) ∧
        (if c.arg = Real.pi then Real.pi else -c.arg) <
          (if a.arg = Real.pi then Real.pi else -a.arg)) ∨
       ((if c.arg = Real.pi then Real.pi else -c.arg) <
          (if a.arg = Real.pi then Real.pi else -a.arg) ∧
        (if a.arg = Real.pi then Real.pi else -a.arg) <
          (if b.arg = Real.pi then Real.pi else -b.arg))) ↔
      ((c.arg < b.arg ∧ b.arg < a.arg) ∨ (b.arg < a.arg ∧ a.arg < c.arg) ∨
        (a.arg < c.arg ∧ c.arg < b.arg)) := by
    have hamin := Complex.neg_pi_lt_arg a
    have hamax := Complex.arg_le_pi a
    have hbmin := Complex.neg_pi_lt_arg b
    have hbmax := Complex.arg_le_pi b
    have hcmin := Complex.neg_pi_lt_arg c
    have hcmax := Complex.arg_le_pi c
    split_ifs <;> grind
  constructor
  · intro h
    refine ⟨hc, hb, ha, hargs.mp ?_⟩
    simpa only [Complex.arg_inv] using h.2.2.2
  · intro h
    refine ⟨inv_ne_zero ha, inv_ne_zero hb, inv_ne_zero hc, ?_⟩
    simpa only [Complex.arg_inv] using hargs.mpr h.2.2.2

theorem argCCW_from_inverse_angleDiff_pi_le {p q s : Circle}
    (hq : ArgCCW (-p) q p) (hs : Real.pi ≤ Circle.angleDiff (p⁻¹) s) :
    ArgCCW p (s⁻¹) q := by
  have hqi := (argCCW_inv_iff p.coe_ne_zero q.coe_ne_zero (-p).coe_ne_zero).mpr hq
  have hqi' : ArgCCW (p⁻¹) (q⁻¹) (-(p⁻¹)) := by
    simpa only [Circle.coe_inv, Circle.coe_neg, inv_neg] using hqi
  have hh := argCCW_of_angleDiff_pi_le (p := p⁻¹) (q := q⁻¹) (s := s) hqi' hs
  have hout := (argCCW_inv_iff (p⁻¹).coe_ne_zero s.coe_ne_zero (q⁻¹).coe_ne_zero).mpr hh
  simpa only [← Circle.coe_inv, inv_inv] using hout

theorem exists_counterclockwise_sequence_or_gap {K : Set Circle} (hK : IsClosed K)
    {p : Circle} (hneg : -p ∈ K) :
    (∃ s : ℕ → Circle, (∀ n, s n ∈ K) ∧
      (∀ n, ArgCCW p (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 p) ∧
      (∀ n (q : Circle), ArgCCW (-p) q p → ArgCCW p (s n) q) ∧
      ∀ n, ArgCCW (s (n + 1)) (-p) p) ∨
    ∃ b ∈ K, b ≠ p ∧ (∀ q ∈ K, ¬ ArgCCW p q b) ∧
      ∀ q : Circle, ArgCCW (-p) q p → ArgCCW p b q := by
  let K' : Set Circle := (fun q => q⁻¹) ⁻¹' K
  have hK' : IsClosed K' := hK.preimage continuous_inv
  have hneg' : -(p⁻¹) ∈ K' := by
    change (-(p⁻¹))⁻¹ ∈ K
    simpa only [inv_neg, inv_inv] using hneg
  rcases exists_clockwise_sequence_or_gap hK' hneg' with
    ⟨s, hs, horder, hhalf, hlim⟩ | ⟨b, hb, hne, hhalf, hgap⟩
  · refine Or.inl ⟨fun n => (s n)⁻¹, hs, ?_, ?_,
      fun n q hq => argCCW_from_inverse_angleDiff_pi_le (p := p) (q := q) hq (hhalf n), ?_⟩
    · intro n
      have hh := (argCCW_inv_iff (p⁻¹).coe_ne_zero (s (n + 1)).coe_ne_zero
        (s n).coe_ne_zero).mpr (horder n)
      simpa only [← Circle.coe_inv, inv_inv] using hh
    · simpa only [inv_inv, Function.comp_def] using (continuous_inv.tendsto (p⁻¹)).comp hlim
    · intro n
      have hstep := (argCCW_iff_angleDiff (p := p⁻¹) (s := s n) (q := s (n + 1))).mp
        (horder n).rotate.rotate
      have hpi : Real.pi < Circle.angleDiff (p⁻¹) (s (n + 1)) :=
        (hhalf n).trans_lt hstep.2
      have hh : ArgCCW (p⁻¹) (-(p⁻¹)) (s (n + 1)) :=
        (argCCW_iff_angleDiff (p := p⁻¹) (s := -(p⁻¹)) (q := s (n + 1))).mpr
          ⟨by rw [angleDiff_neg]; exact Real.pi_pos, by rwa [angleDiff_neg]⟩
      have hout := (argCCW_inv_iff (s (n + 1)).coe_ne_zero (-(p⁻¹)).coe_ne_zero
        (p⁻¹).coe_ne_zero).mpr hh
      simpa only [Circle.coe_inv, Circle.coe_neg, inv_neg, inv_inv] using hout
  · refine Or.inr ⟨b⁻¹, hb, ?_, (fun q hq horder => ?_),
      fun q hq => argCCW_from_inverse_angleDiff_pi_le (p := p) (q := q) hq hhalf⟩
    · intro he
      exact hne (by rw [← he, inv_inv])
    · apply hgap q⁻¹
      · change (q⁻¹)⁻¹ ∈ K
        simpa only [inv_inv] using hq
      · have hh := (argCCW_inv_iff (b⁻¹).coe_ne_zero q.coe_ne_zero p.coe_ne_zero).mpr horder
        simpa only [← Circle.coe_inv, inv_inv] using hh

/-- The counterpart of `exists_clockwise_slopes_or_isGap` on the other side. -/
theorem exists_counterclockwise_slopes_or_isGap (μ : PlaneNorm)
    {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ a ∈ D, IsSupporting μ a) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ D) (hneg : -r ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ, (∀ n, s n ∈ D) ∧
      (∀ n, SlopeCCW r (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 r) ∧
      (∀ n q, q ∈ D → SlopeCCW (-r) q r → SlopeCCW r (s n) q) ∧
      ∀ n, SlopeCCW (s (n + 1)) (-r) r) ∨
    ∃ b : Plane →L[ℝ] ℝ, IsGap D r b ∧
      ∀ q, q ∈ D → SlopeCCW (-r) q r → SlopeCCW r b q := by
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
  have haway (z : Circle) (hz : ∀ q : Circle, ArgCCW (-p) q p → ArgCCW p z q)
      (q : Plane →L[ℝ] ℝ) (hqD : q ∈ D) (hq : SlopeCCW (-r) q r) :
      SlopeCCW r (e.symm z).1 q := by
    have hqc := (supportingCircle_slopeCCW_iff μ ⟨-r, hDs (-r) hneg⟩
      ⟨q, hDs q hqD⟩ ⟨r, hDs r hr⟩).mpr hq
    change ArgCCW (e ⟨-r, hDs (-r) hneg⟩) (e ⟨q, hDs q hqD⟩) p at hqc
    rw [hnegative] at hqc
    apply (supportingCircle_slopeCCW_iff μ ⟨r, hDs r hr⟩ (e.symm z) ⟨q, hDs q hqD⟩).mp
    change ArgCCW p (e (e.symm z)) (e ⟨q, hDs q hqD⟩)
    rw [e.apply_symm_apply]
    exact hz _ hqc
  rcases exists_counterclockwise_sequence_or_gap hK hnegK with
    ⟨s, hs, hmono, hlim, hside, hext⟩ | ⟨b, hb, hne, hgap, hside⟩
  · let t : ℕ → Plane →L[ℝ] ℝ := fun n => (e.symm (s n)).1
    refine Or.inl ⟨t, hs, ?_, ?_, fun n => haway (s n) (hside n), ?_⟩
    · intro n
      apply (supportingCircle_slopeCCW_iff μ ⟨r, hDs r hr⟩
        (e.symm (s (n + 1))) (e.symm (s n))).mp
      change ArgCCW p (e (e.symm (s (n + 1)))) (e (e.symm (s n)))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hmono n
    · have htlim := ((continuous_subtype_val.comp e.symm.continuous).tendsto p).comp hlim
      change Tendsto t atTop (𝓝 (e.symm p).1) at htlim
      have hrinv : e.symm p = ⟨r, hDs r hr⟩ := e.symm_apply_apply _
      rw [hrinv] at htlim
      exact htlim
    · intro n
      apply (supportingCircle_slopeCCW_iff μ (e.symm (s (n + 1)))
        ⟨-r, hDs (-r) hneg⟩ ⟨r, hDs r hr⟩).mp
      change ArgCCW (e (e.symm (s (n + 1)))) (e ⟨-r, hDs (-r) hneg⟩) p
      rw [e.apply_symm_apply, hnegative]
      exact hext n
  · refine Or.inr ⟨(e.symm b).1, ⟨hr, hb, ?_, ?_⟩, haway b hside⟩
    · intro heq
      apply hne
      have hsub : e.symm b = ⟨r, hDs r hr⟩ := Subtype.ext heq.symm
      exact (e.apply_symm_apply b).symm.trans (congrArg e hsub)
    · intro q hq horder
      apply hgap (e ⟨q, hDs q hq⟩)
      · change (e.symm (e ⟨q, hDs q hq⟩)).1 ∈ D
        simpa only [Homeomorph.symm_apply_apply] using hq
      · have hh := (supportingCircle_slopeCCW_iff μ ⟨r, hDs r hr⟩
          ⟨q, hDs q hq⟩ (e.symm b)).mpr horder
        change ArgCCW p (e ⟨q, hDs q hq⟩) (e (e.symm b)) at hh
        rw [e.apply_symm_apply] at hh
        exact hh

end AhlbergHoffman.A2.PartC.Barrier
