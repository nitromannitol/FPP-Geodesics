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

/-!
# The cross-root transfer and the zero–one dichotomy for `2^ℵ₀` rays
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem ae_card_rays_continuum_transfer_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ u v : ℤ × ℤ, Cardinal.mk (rays ω v) = Cardinal.continuum →
      Cardinal.mk (rays ω u) = Cardinal.continuum :=
  ae_card_rays_continuum_transfer_of P hP
    (fun _ _ _ E hE Q hQ _ _ _ h₁ h₂ hg l r => mem_cyl_of_endsLE_proof ‹_› hE hQ h₁ h₂ hg l r)
    (fun _ hω _ E hE _ _ h₁ h₂ h₁₂ hne => isClosed_rootedInterval_proof hω hE h₁ h₂ h₁₂ hne)
    (fun G _ => exists_fusion_selector_proof P hP G)

theorem ae_card_rays_eq_continuum_or_ae_ne_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) = Cardinal.continuum) ∨
      ∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) ≠ Cardinal.continuum :=
  ae_card_rays_eq_continuum_or_ae_ne_of_transfer P hP (ae_card_rays_continuum_transfer_proof P hP)

end AhlbergHoffman.A2.PartD
