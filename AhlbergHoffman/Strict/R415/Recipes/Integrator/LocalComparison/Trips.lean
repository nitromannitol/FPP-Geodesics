/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.SelectedCosts

/-! # The actual two- or three-interval comparisons

The tracked subtype is only a
domain for deterministic selection; all probability remains on I.Ω.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def comparisonTracking (I : Run P p S) (l l' : I.Λ) (b b' : Fin (I.plan.phaseSize : ℕ)) : Set I.Ω :=
  {ω | TracksAt I (Gauges.nominalPoint I l) (Gauges.copyOrientation I l.2.1) l.2.2.1
      (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω) 4 ∧
    TracksAt I (Gauges.nominalPoint I l) (Gauges.copyOrientation I l'.2.1) l'.2.2.1
      (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' ω) 4 ∧
    TracksAt I (Gauges.nominalPoint I l) (auxDirection I l) 0 (auxRoad I l ω) 4}

theorem ae_comparisonTracking (hPF : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b b' : Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ω ∈ comparisonTracking I l l' b b' := by
  filter_upwards [ae_phase_centered_tracking hPF I hdiv l b,
    ae_phase_centered_tracking hPF I hdiv l' b', ae_aux_tracking hPF I l] with ω hR hS hU
  exact ⟨fun u => (hR u).trans (by norm_num),
    tracksAt_change_center I _ _ _ _ _ hS (registered_nominal_distance I l l' hw a hz), hU⟩

def directPair (I : Run P p S) (l l' : I.Λ) (b b' : Fin (I.plan.phaseSize : ℕ))
    (hne : Gauges.copyOrientation I l.2.1 ≠ Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') :
    P1.WindowPair ((l.2.2.1 : ℝ)-8) (l.2.2.1+8) ((l'.2.2.1 : ℝ)-8) (l'.2.2.1+8) :=
  ⟨(Gauges.roadAtPhase I (labelWorld l) l.2.1 b q.1,
      Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' q.1),
    windowMeeting_of_tracking I _ _ _ _ _ _ _ hne q.2.1 q.2.2.1⟩

def leftAuxPair (I : Run P p S) (l l' : I.Λ) (b b' : Fin (I.plan.phaseSize : ℕ))
    (q : comparisonTracking I l l' b b') :
    P1.WindowPair ((l.2.2.1 : ℝ)-8) (l.2.2.1+8) ((0 : ℝ)-8) (0+8) :=
  ⟨(Gauges.roadAtPhase I (labelWorld l) l.2.1 b q.1, auxRoad I l q.1),
    by simpa only [Int.cast_zero, zero_sub, zero_add] using
      windowMeeting_of_tracking I _ _ _ _ _ _ 0
        (transverse_ne (Gauges.copyOrientation I l.2.1)).symm q.2.1 q.2.2.2⟩

def rightAuxPair (I : Run P p S) (l l' : I.Λ) (b b' : Fin (I.plan.phaseSize : ℕ))
    (ho : Gauges.copyOrientation I l.2.1 = Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') :
    P1.WindowPair ((l'.2.2.1 : ℝ)-8) (l'.2.2.1+8) ((0 : ℝ)-8) (0+8) :=
  ⟨(Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' q.1, auxRoad I l q.1),
    by simpa only [Int.cast_zero, zero_sub, zero_add] using
      windowMeeting_of_tracking I _ _ _ _ _ _ 0
        (by rw [← ho]; exact (transverse_ne (Gauges.copyOrientation I l.2.1)).symm)
        q.2.2.1 q.2.2.2⟩

def directComparison (I : Run P p S) (l l' : I.Λ) (a b b' : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (hne : Gauges.copyOrientation I l.2.1 ≠ Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') : ℝ :=
  let x := directPair I l l' b b' hne q
  let ij := P1.canonicalWindowPair _ _ _ _ x
  let e := Gauges.environment I (labelWorld l) q.1
  signedCost I.f.h e x.1.1 (cutParameter x.1.1 (l.2.2.1 : ℝ)) ij.1 -
    signedCost I.f.h e x.1.2 (cutParameter x.1.2 (l'.2.2.1 : ℝ)) ij.2 +
    anchorComparison I l a H l' b' q.1 - anchorComparison I l a H l b q.1

def joinedComparison (I : Run P p S) (l l' : I.Λ) (a b b' : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (ho : Gauges.copyOrientation I l.2.1 = Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') : ℝ :=
  let x := leftAuxPair I l l' b b' q
  let y := rightAuxPair I l l' b b' ho q
  let ij := P1.canonicalWindowPair _ _ _ _ x
  let i'j' := P1.canonicalWindowPair _ _ _ _ y
  let e := Gauges.environment I (labelWorld l) q.1
  signedCost I.f.h e x.1.1 (cutParameter x.1.1 (l.2.2.1 : ℝ)) ij.1 -
    signedCost I.f.h e y.1.1 (cutParameter y.1.1 (l'.2.2.1 : ℝ)) i'j'.1 +
    P1.vertexSignedCost I.f.h e (auxRoad I l q.1) ij.2 i'j'.2 +
    anchorComparison I l a H l' b' q.1 - anchorComparison I l a H l b q.1

theorem directComparison_eq (I : Run P p S) (l l' : I.Λ)
    (a b b' : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (hne : Gauges.copyOrientation I l.2.1 ≠ Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') :
    let x := directPair I l l' b b' hne q
    let ij := P1.canonicalWindowPair _ _ _ _ x
    let e := Gauges.environment I (labelWorld l) q.1
    directComparison I l l' a b b' H hne q =
      signedCost I.f.h e x.1.1 (phaseAnchorParameter I l b q.1) ij.1 -
      signedCost I.f.h e x.1.2 (phaseAnchorParameter I l' b' q.1) ij.2 := by
  intro x ij e
  unfold directComparison
  rw [anchorComparison_eq I l l' a b' H hH hscale q.1 q.2.2.1,
    anchorComparison_eq I l l a b H hH hscale q.1 q.2.1]
  have he : ∀ (u v s t : ℝ), u-v+s-t = (u-t)-(v-s) := by intros; ring
  rw [he]
  simp only [directPair]
  rw [signedCost_sub_start, signedCost_sub_start]
  rfl

theorem joinedComparison_eq (I : Run P p S) (l l' : I.Λ)
    (a b b' : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (ho : Gauges.copyOrientation I l.2.1 = Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') :
    let x := leftAuxPair I l l' b b' q
    let y := rightAuxPair I l l' b b' ho q
    let ij := P1.canonicalWindowPair _ _ _ _ x
    let i'j' := P1.canonicalWindowPair _ _ _ _ y
    let e := Gauges.environment I (labelWorld l) q.1
    joinedComparison I l l' a b b' H ho q =
      signedCost I.f.h e x.1.1 (phaseAnchorParameter I l b q.1) ij.1 +
      signedCost I.f.h e (auxRoad I l q.1) ij.2 i'j'.2 -
      signedCost I.f.h e y.1.1 (phaseAnchorParameter I l' b' q.1) i'j'.1 := by
  intro x y ij i'j' e
  unfold joinedComparison
  rw [anchorComparison_eq I l l' a b' H hH hscale q.1 q.2.2.1,
    anchorComparison_eq I l l a b H hH hscale q.1 q.2.1]
  have he : ∀ (u v m s t : ℝ), u-v+m+s-t = (u-t)+m-(v-s) := by intros; ring
  rw [he]
  simp only [leftAuxPair, rightAuxPair]
  rw [signedCost_sub_start, signedCost_sub_start]
  congr 2
  exact (P1.roadSignedCost_int I.f.h e (auxRoad I l q.1) ij.2 i'j'.2).symm

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
