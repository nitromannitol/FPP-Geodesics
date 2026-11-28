/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Assembly.Contact
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit

/-!
# A deterministic supporting slope for the contact arc

In the stationary calibrated weak limit, the stationary cocycle lemma gives a random linear asymptote `R` of the cocycle,
and its recovering case puts the directions of every calibrated arrow ray in the contact arc of `R`. On the
positive-probability event that the arrow ray at the origin is the retained family ray, whose
direction set is the deterministic set `K`, one realized `R w` is a deterministic supporting
slope with `K` in its contact arc. Both statements of the stationary cocycle lemma enter as premises identical to their
conclusions (the first on the weak-limit state space).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The conclusion of the stationary cocycle lemma (`exists_stationaryCocycle_slope`) on the weak-limit state space. -/
def StationaryCocycleSlope (P : Measure Config) : Prop :=
  ∀ {Q : Measure WeakState} {τ : ℤ × ℤ → WeakState → WeakState} {π : WeakState → Config},
    R418.IsStationaryExtension P Q τ π →
    ∀ {b : WeakState → ℤ × ℤ → ℤ × ℤ → ℝ}, (∀ x y, Measurable fun w => b w x y) →
    (∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z)) →
    (∀ᵐ w ∂Q, IsCocycle (b w)) → (∀ᵐ w ∂Q, IsDominated (π w) (b w)) →
    ∃ R : WeakState → Plane →L[ℝ] ℝ, (∀ v, Measurable fun w => R w v) ∧
      (∀ z, ∀ᵐ w ∂Q, R (τ z w) = R w) ∧
      (∀ᵐ w ∂Q, Tendsto (fun z : ℤ × ℤ => |b w 0 z - R w (toPlane z)| / ‖toPlane z‖) cofinite
        (𝓝 0)) ∧
      ∀ z : ℤ × ℤ, ∫ w, R w (toPlane z) ∂Q = ∫ w, b w 0 z ∂Q

/-- The conclusion of the stationary cocycle lemma, recovering case (`isSupporting_of_isRecovering`). -/
def SupportingOfRecovering : Prop :=
  ∀ (μ : PlaneNorm) {ω : Config}, IsMetricConfig ω →
    Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite
      (𝓝 0) →
    ∀ {b : ℤ × ℤ → ℤ × ℤ → ℝ}, IsCocycle b → IsDominated ω b → IsRecovering ω b →
    ∀ {R : Plane →L[ℝ] ℝ},
      Tendsto (fun z : ℤ × ℤ => |b 0 z - R (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) →
      IsSupporting μ R ∧ ∀ g : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) →
        (∀ i j, i ≤ j → b (g i) (g j) = (passageTime ω (g i) (g j) : ℝ)) →
          dir g ⊆ contactArc μ R

/-- A positive-probability agreement of an arrow ray with the retained family ray, a deterministic
common direction set and the weak-limit structure give a deterministic supporting slope with all
directions of the family in its contact arc. -/
theorem exists_supporting_contactArc_of_weakLimit
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hA11 : StationaryCocycleSlope P) (hA13 : SupportingOfRecovering)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {K : Set Plane}
    (hK : ∀ᵐ ω ∂P, ∀ x, dir (G ω x) = K)
    {ν : ProbabilityMeasure WeakState} (hν : IsStationaryCalibratedWeakLimit P ν)
    (hhalf : (1 / 2 : ℝ≥0∞) ≤ (ν : Measure WeakState)
      {w | arrowPath (weakStateArrow w) 0 = G (weakStateEnv w) 0}) :
    ∃ r : Plane →L[ℝ] ℝ, IsSupporting μ r ∧ ∀ᵐ ω ∂P, ∀ x, dir (G ω x) ⊆ contactArc μ r := by
  have hE := hν.stationary
  obtain ⟨R, -, -, hAsym, -⟩ := hA11 hE hν.measurableCocycle hν.cocycleCovariant
    (by filter_upwards [hν.calibrated] with w h using h.1)
    (by filter_upwards [hν.calibrated] with w h using h.2.1)
  have hpos : (ν : Measure WeakState)
      {w | arrowPath (weakStateArrow w) 0 = G (weakStateEnv w) 0} ≠ 0 := by
    intro h0
    rw [h0] at hhalf
    exact absurd hhalf (not_le.2 (by simp))
  have hmetric := hE.ae_factor (ae_isMetricConfig P hP)
  have hshape := hE.ae_factor hμ
  have hKw := hE.ae_factor hK
  have hgood : ∀ᵐ w ∂(ν : Measure WeakState),
      w ∈ {w | arrowPath (weakStateArrow w) 0 = G (weakStateEnv w) 0} →
        IsSupporting μ (R w) ∧ dir (G (weakStateEnv w) 0) ⊆ contactArc μ (R w) := by
    filter_upwards [hν.calibrated, hAsym, hmetric, hshape] with w h1 h2 h3 h4 hwE
    obtain ⟨hcoc, hdom, hrec, harrow⟩ := h1
    obtain ⟨hs, hd⟩ := hA13 μ h3 h4 hcoc hdom hrec h2
    refine ⟨hs, ?_⟩
    have := hd _ (harrow 0).1 (harrow 0).2
    rw [← (show arrowPath (weakStateArrow w) 0 = G (weakStateEnv w) 0 from hwE)]
    exact this
  obtain ⟨w, hw, hgw, hKw'⟩ :=
    ((frequently_ae_mem_iff.2 hpos).and_eventually (hgood.and hKw)).exists
  obtain ⟨hsupp, hdirs⟩ := hgw hw
  have hsub : K ⊆ contactArc μ (R w) := by
    rw [← hKw' 0]
    exact hdirs
  refine ⟨R w, hsupp, ?_⟩
  filter_upwards [hK] with ω h x
  rw [h x]
  exact hsub

end AhlbergHoffman.A2.PartB.Ideal
