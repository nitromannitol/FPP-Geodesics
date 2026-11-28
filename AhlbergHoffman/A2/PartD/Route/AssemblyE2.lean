/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ContinuumTransfer
public import AhlbergHoffman.A2.PartD.Route.ContinuumRays
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.Selector
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.GapFamily
public import AhlbergHoffman.A2.PartD.Route.GapMass
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.LabelIndependence
public import AhlbergHoffman.A2.PartD.Route.CEqualsDDeduction
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2Core

/-!
# Assembly of the cross-root transfer, the ray cardinality, the mass of a gap and the deduction of `C = D`

The cross-root transfer, the determinism of the ray cardinality, the positive mean mass of a gap, the
zero–one collapse, and the deduction of `C = D` (modulo non-affinity).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem integral_cutMass_gap_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) :
    (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P =
        ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P ∧
      0 < ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P :=
  integral_cutMass_gap_of
    (fun hω _ _ hm _ _ _ hE hL hU hELU _ hg hLgU =>
      splitMeasure_gap_pos_proof hω hm hE hL hU hELU hg hLgU)
    P hP hab hGa hGb hGm hne M hM

theorem exists_const_of_sublevel_classes_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (F : Config → (ℕ → ℤ × ℤ) → ℝ)
    (hF01 : ∀ ω h, F ω h ∈ Icc (0 : ℝ) 1)
    (hFm : Measurable (fun p : Config × (ℕ → ℤ × ℤ) => F p.1 p.2))
    (hFcov : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
      F (latticeShift z ω) h = F ω (fun k => h k + z))
    (hFtail : ∀ᵐ ω ∂P, ∀ h h' : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) → h' ∈ rays ω (h' 0) → Coalesce h h' →
      F ω h = F ω h')
    (hFmono : ∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (h h' : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
      h' ∈ rays ω x' → EndsCCW (Ga ω x') h' (Gb ω x') → EndsLE (Gm ω 0) h h' → F ω h ≤ F ω h') :
    ∃ α : ℝ, α ∈ Icc (0 : ℝ) 1 ∧ ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays ω x →
      EndsCCW (Ga ω x) h (Gb ω x) → F ω h = α :=
  exists_const_of_sublevel_classes_of P hP hab hGa hGb
    (ae_endsLE_iff_endsCCW_of_mem_gap_proof P hP hab hGa hGb hGm) hne F hF01 hFm hFcov hFtail hFmono

theorem gap_empty_of_forall_busemannLinearTo_of13 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hD13 : (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ), (∀ x k, Measurable fun ω => H ω x k) →
      (∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) →
      ∀ (L : ℕ → ℕ), Tendsto L atTop atTop →
      P {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
        Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)} = 0)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (harb : SlopeCCW a r b)
    (hlin : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      BusemannLinearTo ω g r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) :=
  gap_empty_of_forall_busemannLinearTo_of P hP hab hGa hGb hD13
    (exists_allRootFamily_in_gap_proof P hP hGa hGb) μ hμ hr harb hlin

end AhlbergHoffman.A2.PartD
