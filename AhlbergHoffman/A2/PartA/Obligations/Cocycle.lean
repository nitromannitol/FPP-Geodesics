/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.RecoveringSupportAux

/-!
# Stationary cocycles

A stationary cocycle on a stationary extension `(Ω, Q, τ, π)` (`Core/Stationary.lean`) is a family
`b w : ℤ² → ℤ² → ℝ`, measurable in `w` for each pair, covariant under the joint shifts (almost surely),
additive and dominated by the passage time of `π w`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- **Asymptotic linear functional of a stationary cocycle**: under A2, a dominated additive stationary cocycle has a
`ℤ²`-invariant random linear functional `R` with `b(0, z) = R(z) + o(|z|)` almost surely (uniformly as
`|z| → ∞`) and `E R(z) = E b(0, z)`. -/
theorem exists_stationaryCocycle_slope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π) {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, IsCocycle (b w)) (hdom : ∀ᵐ w ∂Q, IsDominated (π w) (b w)) :
    ∃ R : Ω → Plane →L[ℝ] ℝ, (∀ v, Measurable fun w => R w v) ∧
      (∀ z, ∀ᵐ w ∂Q, R (τ z w) = R w) ∧
      (∀ᵐ w ∂Q, Tendsto (fun z : ℤ × ℤ => |b w 0 z - R w (toPlane z)| / ‖toPlane z‖) cofinite
        (𝓝 0)) ∧
      ∀ z : ℤ × ℤ, ∫ w, R w (toPlane z) ∂Q = ∫ w, b w 0 z ∂Q := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨R, hRm, hRinv, hAsym, -, hInt⟩ :=
    cshape_of_assumptionA2 hP hμ hE hb hcov hcoc hdom
  refine ⟨R, hRm, ?_, ?_, ?_⟩
  · intro z
    exact Filter.Eventually.of_forall fun w => hRinv z w
  · filter_upwards [hAsym] with w hw
    simpa only [R418.AsympLinearTo] using hw
  · intro z
    exact (hInt z).2

/-- **Deterministic slope of an environmental cocycle**: under A2, a dominated additive cocycle
that is a measurable covariant function of the weights has a deterministic slope `r`:
`b(0, z) = r(z) + o(|z|)` almost surely and `E b(0, z) = r(z)`. -/
theorem exists_slope_of_environmental (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {b : Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hb : ∀ x y, Measurable fun ω => b ω x y)
    (hcov : ∀ᵐ ω ∂P, ∀ z x y, b (latticeShift z ω) x y = b ω (x + z) (y + z))
    (hcoc : ∀ᵐ ω ∂P, IsCocycle (b ω)) (hdom : ∀ᵐ ω ∂P, IsDominated ω (b ω)) :
    ∃ r : Plane →L[ℝ] ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ => |b ω 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite
        (𝓝 0)) ∧
      ∀ z : ℤ × ℤ, ∫ ω, b ω 0 z ∂P = r (toPlane z) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  let hE := AhlbergHoffman.A2.isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hcov' : ∀ᵐ ω ∂P, ∀ z x y,
      b (R418.envAct z ω) x y = b ω (x + z) (y + z) := by
    filter_upwards [hcov] with ω hω
    intro z x y
    rw [R418.envAct, ← AhlbergHoffman.A2.latticeShift_eq_shift]
    exact hω z x y
  obtain ⟨R, hRm, hRinv, hAsym, hInt⟩ :=
    exists_stationaryCocycle_slope hP hE hb hcov' hcoc hdom
  have hInvCoord (v : Plane) (z : ℤ × ℤ) :
      (fun ω => R ω v) ∘ AhlbergHoffman.A2.latticeShift z =ᵐ[P] fun ω => R ω v := by
    filter_upwards [hRinv z] with ω hω
    change R (AhlbergHoffman.A2.latticeShift z ω) v = R ω v
    simpa only [AhlbergHoffman.A2.latticeShift_eq_shift, R418.envAct] using
      congrArg (fun L : Plane →L[ℝ] ℝ => L v) hω
  have hconst (v : Plane) : ∃ c : ℝ, (fun ω => R ω v) =ᵐ[P] fun _ => c :=
    AhlbergHoffman.A2.exists_ae_eq_const_of_latticeShift hP.ergodic (hRm v)
      (fun z => hInvCoord v z)
  obtain ⟨c₀, h₀⟩ := hconst Convex.e0
  obtain ⟨c₁, h₁⟩ := hconst Convex.e1
  let r : Plane →L[ℝ] ℝ := R418.linearOfPair c₀ c₁
  have hRr : R =ᵐ[P] fun _ => r := by
    filter_upwards [h₀, h₁] with ω e₀ e₁
    rw [R418.eq_linearOfPair (R ω), e₀, e₁]
  refine ⟨r, ?_, ?_⟩
  · filter_upwards [hAsym, hRr] with ω hω hωr
    simpa only [← hωr] using hω
  · intro z
    calc
      ∫ ω, b ω 0 z ∂P = ∫ ω, R ω (toPlane z) ∂P := (hInt z).symm
      _ = ∫ ω, r (toPlane z) ∂P := integral_congr_ae <| by
        filter_upwards [hRr] with ω hω
        exact congrArg (fun L : Plane →L[ℝ] ℝ => L (toPlane z)) hω
      _ = r (toPlane z) := by simp

/-- **Recovering cocycles are supporting** (pathwise): on the metric event, with the
fixed-root shape estimate for `μ`, a dominated recovering additive cocycle with linear asymptote `R` has `R`
supporting (`R ∈ 𝒮`), and every ray calibrated by it has its directions in the contact arc `S_R`. -/
theorem isSupporting_of_isRecovering (μ : PlaneNorm) {ω : Config} (hω : IsMetricConfig ω)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hcoc : IsCocycle b) (hdom : IsDominated ω b)
    (hrec : IsRecovering ω b) {R : Plane →L[ℝ] ℝ}
    (hR : Tendsto (fun z : ℤ × ℤ => |b 0 z - R (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)) :
    IsSupporting μ R ∧ ∀ g : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) →
      (∀ i j, i ≤ j → b (g i) (g j) = (passageTime ω (g i) (g j) : ℝ)) → dir g ⊆ contactArc μ R := by
  classical
  let next : ℤ × ℤ → ℤ × ℤ := fun x => Classical.choose (hrec x).2
  have hnext (x : ℤ × ℤ) : IsTightSuccessor ω b x (next x) :=
    Classical.choose_spec (hrec x).2
  let g : ℕ → ℤ × ℤ := Nat.rec 0 (fun _ x => next x)
  have hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1)) := by
    intro k
    change IsTightSuccessor ω b (g k) (next (g k))
    exact hnext (g k)
  obtain ⟨hg, hcal⟩ := mem_rays_of_isTightSuccessor hcoc hdom hstep
  have hbase := isSupporting_contactArc_of_calibratedCocycleRay μ hω hshape hcoc hdom hR hg hcal
  refine ⟨hbase.1, ?_⟩
  intro f hf hcalf
  exact (isSupporting_contactArc_of_calibratedCocycleRay μ hω hshape hcoc hdom hR hf hcalf).2

end AhlbergHoffman.A2.PartA
