/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.PartA.ContactAux
public import AhlbergHoffman.A2.PartA.ContactAuxForward
public import AhlbergHoffman.A2.PartA.References.AssemblyAux
public import AhlbergHoffman.A2.PartA.References.BarrierAux

/-!
# Canonical families at one-sided supports and graphs in one contact sector

The endpoint slope proposition has these steps: level-set weak limit, slope identification, upward finite-edge
modification, polygon barrier and least-ancestor transport, environmental selection, finite ancestry.
The contact sector lemma concerns graphs in one contact sector. Both use marked weak limits, and are split into
helper lemmas along these steps.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

/-- **Endpoint slopes**: under A2, every endpoint (extreme point) of `I_p`, `p ∈ ∂B`,
is the asymptotic slope of an environmental coalescing family. -/
theorem extremePoints_supportSet_subset_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (p : Plane) (hp : μ.1 p = 1) :
    (supportSet μ p).extremePoints ℝ ⊆ slopeSet P := by
  exact extremePoints_supportSet_subset_slopeSet_of_barrier
    (fun {_} _ {_} _ hP μ hμ {_ _ _} hE {_} hd hcov hgeo r hr hdir n hn hcone hnc =>
      exists_finite_barrier_event hP μ hμ hE hd hcov hgeo r hr hdir n hn hcone hnc)
    P hP μ hμ p hp

/-- **Coalescence in one contact sector**: under A2, a stationary compatible geodesic arrow graph on a
stationary extension whose rays have their directions in a single deterministic contact arc `S_r` coalesces
almost surely. -/
theorem ae_coalesce_of_dir_subset_contactArc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r) :
    ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y) := by
  obtain ⟨p, s, hp, hs, hsub⟩ := exists_extreme_support_contactArc_subset μ hr
  obtain ⟨G, hG⟩ := extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp hs
  have hdirs : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ s := by
    filter_upwards [hdir] with w hw x
    exact (hw x).trans hsub
  have hfinite := ae_finite_ancestors_of_canonical_contactArc hP μ hμ hE hd hcov hgeo hG hdirs
  exact ae_coalesce_of_finite_ancestors_contactArc hP μ hμ hE hd hcov hgeo hr hdir hfinite

end AhlbergHoffman.A2.PartA
