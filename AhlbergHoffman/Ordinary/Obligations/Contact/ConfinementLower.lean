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
public import AhlbergHoffman.Ordinary.Obligations.Contact.Confinement
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.Contact.ConfinementLowerAuxGeometry

/-!
# Confinement for contacts in the lower half-plane (8.0, reflected)

Source: Part I, Sections 11 and 12 ((8.0) for `-J` "in the frame with reversed vertical coordinate and the same horizontal axis"; "reflection gives the corresponding assertion in `H^-` for `-U`").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Confinement for contacts in the lower half-plane (8.0, reflected)** (Part I, Sections 11 and 12). Under the broader law,
almost surely the following holds for every compact set `U` of unit vectors in the open lower half-plane that contains
the contact of the derivative of `μ` at each of its points: for every `A` and `ε > 0`, for all large `R` and every site
`a` with `|a| ≤ A R`, for all sufficiently late terminals `z → U`, every simple minimizer from `a` to `z` stays within
distance `ε R` of `a` at each of its vertices on or above the row of `a`. -/
theorem ae_confinement_lower (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ u 1 < 0) →
      (∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) →
      ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
        ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ ε * R := by
  obtain ⟨F, hF, hPF⟩ := hP.exists_isIIDWeights
  have hsr := shapeNorm_swap_and_reflect P F hPF μ hμ
  have hμR : ∀ x, μ.1 (ConfinementLowerAux.reflLIE x) = μ.1 x :=
    ConfinementLowerAux.norm_reflLIE μ (fun x => (hsr x).1) (fun x => (hsr x).2)
  have hmp := ConfinementLowerAux.measurePreserving_comp_mapEdgeSet hPF ConfinementLowerAux.reflIso
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_confinement P hP μ hμ)] with ω hω
  intro U hUc hUh hUd A ε hε
  have hU' := hω (ConfinementLowerAux.reflLIE '' U) (hUc.image ConfinementLowerAux.reflLIE.continuous)
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hu1, hu2⟩ := hUh u hu
      refine ⟨by rw [LinearIsometryEquiv.norm_map, hu1], ?_⟩
      rw [ConfinementLowerAux.reflLIE_apply_one]
      linarith)
    (ConfinementLowerAux.reflect_contact_closure hμR hUd) A ε hε
  filter_upwards [hU'] with R hR a ha
  have h1 := hR (ConfinementLowerAux.reflIso a) (by rwa [ConfinementLowerAux.norm_toPlane_reflIso])
  filter_upwards [(ConfinementLowerAux.tendsto_reflIso_toContact U).eventually h1] with z hz p hp hgeo w hw haw
  have hpath : (p.map ConfinementLowerAux.reflIso.toHom).IsPath :=
    (SimpleGraph.Walk.isPath_map_iff_of_injective ConfinementLowerAux.reflIso.injective).2 hp
  have hsupp : ConfinementLowerAux.reflIso w ∈ (p.map ConfinementLowerAux.reflIso.toHom).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.2 ⟨w, hw, rfl⟩
  have h2 := hz _ hpath (ConfinementLowerAux.isGeodesic_map_reflIso ω p hgeo) _ hsupp
    (by simpa [ConfinementLowerAux.reflIso_apply] using haw)
  rwa [ConfinementLowerAux.norm_toPlane_reflIso_sub] at h2

end AhlbergHoffman.Ordinary
