/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactOrderAuxGeometry

/-!
# Contacts of a form with positive second coefficient, and their order

Source: Part I, Section 8 (signed frame: contacts lie in the open upper semicircle; contact parameters of `f_r` are below those of `f_s` for `r < s`).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Contacts of a form with positive second coefficient, and their order** (Part I, Section 8). For a norm with the
coordinate symmetries that is differentiable away from the origin, every contact of a supporting form `f` with
`f e₂ > 0` has positive second coordinate; and for two such forms with `f e₁ < g e₁`, every contact `u` of `f` lies
strictly to the left of every contact `v` of `g`, i.e. `u₀ / u₁ < v₀ / v₁`. -/
theorem contactArc_pos_and_lt_of_firstCoeff_lt (μ : PlaneNorm)
    (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x) (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) (f g : Plane →L[ℝ] ℝ)
    (hf : IsSupporting μ f) (hg : IsSupporting μ g) (hf2 : 0 < f (!₂[0, 1])) (hg2 : 0 < g (!₂[0, 1])) :
    (∀ u ∈ contactArc μ f, 0 < u 1) ∧
      (f (!₂[1, 0]) < g (!₂[1, 0]) →
        ∀ u ∈ contactArc μ f, ∀ v ∈ contactArc μ g, u 0 * v 1 < v 0 * u 1) := by
  refine ⟨fun u hu => ContactOrderAux.pos_snd_of_mem_contactArc μ hswap hrefl hdiff hf hf2 hu,
    fun hfg u hu v hv => ?_⟩
  exact ContactOrderAux.mul_lt_of_firstCoeff_lt μ hswap hrefl hdiff hf hg hf2 hg2 hfg hu hv

end AhlbergHoffman.Ordinary
