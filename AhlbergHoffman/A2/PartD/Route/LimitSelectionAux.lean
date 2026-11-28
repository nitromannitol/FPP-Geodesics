/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.References.CalibrationAux
public import AhlbergHoffman.A2.PartA.References.EnvironmentalAux

/-!
# The calibrated arrow graph of a recovering cocycle is the canonical family

A wrapper on the pathwise contact-arc statement for recovering cocycles, coalescence of stationary arrow graphs
with contact-arc directions, calibration to Busemann functions, the environmental family attached to a stationary
arrow graph, and uniqueness of canonical families.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.A2.PartD

/-- **Recovering corollary**: on a stationary extension, let `b` be a measurable covariant dominated recovering
additive cocycle, `d` a measurable covariant arrow field whose arrow paths are geodesic rays and select tight
successors, and suppose `b(0, z) = r(z) + o(|z|)` a.s. for a deterministic `r`. Then `r ∈ D` and `arrowPath (d w) x =
G_r(π w, x)` almost surely, for every canonical family `G_r` with slope `r`. -/
theorem ae_arrowPath_eq_canonical_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ} {d : Ω → ℤ × ℤ → ℤ × ℤ}
    (hd : ∀ x, Measurable fun w => d w x)
    (hdcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hcoc : ∀ᵐ w ∂Q, IsCocycle (b w)) (hdom : ∀ᵐ w ∂Q, IsDominated (π w) (b w))
    (hrec : ∀ᵐ w ∂Q, IsRecovering (π w) (b w))
    (htight : ∀ᵐ w ∂Q, ∀ x, IsTightSuccessor (π w) (b w) x (x + d w x))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) {r : Plane →L[ℝ] ℝ}
    (hr : ∀ᵐ w ∂Q, Tendsto (fun z : ℤ × ℤ => |b w 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)) :
    r ∈ slopeSet P ∧ ∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r →
      ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x = G (π w) x := by
  have hQ : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  have hpush : ∀ {p : Config → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ w ∂Q, p (π w) :=
    fun h => hE.measurePreserving_factor.quasiMeasurePreserving.ae h
  obtain ⟨μ, hμ, -⟩ := AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2 P hP
  have hshape := hpush hμ
  have hmetric := hpush (ae_isMetricConfig P hP)
  -- the calibration of every arrow path
  have hcal : ∀ᵐ w ∂Q, ∀ x i j, i ≤ j → b w (arrowPath (d w) x i) (arrowPath (d w) x j) =
      (passageTime (π w) (arrowPath (d w) x i) (arrowPath (d w) x j) : ℝ) := by
    filter_upwards [hcoc, hdom, htight] with w h1 h2 h3 x
    refine (AhlbergHoffman.A2.PartA.mem_rays_of_isTightSuccessor h1 h2 (g := arrowPath (d w) x)
      fun k => ?_).2
    rw [arrowPath_succ]
    exact h3 _
  -- the contact arc
  have hA13 : ∀ᵐ w ∂Q, IsSupporting μ r ∧ ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r := by
    filter_upwards [hmetric, hshape, hcoc, hdom, hrec, hr, hgeo, hcal] with w hm hs h1 h2 h3 h4 h5 h6
    obtain ⟨hsupp, hdir⟩ := AhlbergHoffman.A2.PartA.isSupporting_of_isRecovering μ hm hs h1 h2 h3 h4
    exact ⟨hsupp, fun x => hdir _ (by simpa [arrowPath_zero] using h5 x) (h6 x)⟩
  have hsupp : IsSupporting μ r := by
    obtain ⟨w, hw⟩ := hA13.exists
    exact hw.1
  have hcoal := AhlbergHoffman.A2.PartA.ae_coalesce_of_dir_subset_contactArc hP μ hμ hE hd hdcov hgeo
    hsupp (hA13.mono fun w hw => hw.2)
  have hBus : ∀ᵐ w ∂Q, ∀ x, IsBusemann (π w) (arrowPath (d w) x) (b w) := by
    filter_upwards [hcoc, hgeo, hcoal, hcal] with w h1 h2 h3 h4
    exact AhlbergHoffman.A2.PartA.isBusemann_of_calibrated_coalescing_arrows (π w) (d w) (b w) h1
      h2 h3 h4
  have hslope : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (arrowPath (d w) 0) r := by
    filter_upwards [hBus, hr] with w h1 h2
    exact ⟨b w, h1 0, h2⟩
  obtain ⟨G0, hG0, hG0eq⟩ :=
    AhlbergHoffman.A2.PartA.exists_environmental_family_of_stationary_coalescing_arrows hP hE hd hdcov
      hgeo hcoal r hslope
  refine ⟨⟨G0, hG0⟩, fun G hG => ?_⟩
  have hu := hpush (AhlbergHoffman.A2.PartA.ae_eq_of_isCanonicalFamily P hP hG0 hG)
  filter_upwards [hG0eq, hu] with w h1 h2 x
  rw [← h1 x, h2 x]

end AhlbergHoffman.A2.PartD
