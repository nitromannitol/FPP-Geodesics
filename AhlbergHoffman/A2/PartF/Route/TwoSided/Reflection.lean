/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Ends

/-!
# Reflected chart and canonical data

Assemble the explicit reflected data using the reflected chart, canonical families, Busemann cocycles and event identity.
The horizontal reflection is a measurable involution preserving the configuration law,
so its preimage preserves the measure of every set, including nonmeasurable events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TwoSidedAux

/-- Horizontal reflection as a measurable equivalence of configuration spaces. -/
def horizontalConfigEquiv : Config ≃ᵐ Config where
  toFun := PartA.configMap gridHRefl
  invFun := PartA.configMap gridHRefl
  left_inv := configMap_gridHRefl_gridHRefl
  right_inv := configMap_gridHRefl_gridHRefl
  measurable_toFun := PartA.measurable_configMap gridHRefl
  measurable_invFun := PartA.measurable_configMap gridHRefl

end TwoSidedAux

open TwoSidedAux in
/-- Reflection transports the left event to a right event of equal measure. -/
theorem Route.F440 (hF460 : Stmt.F460) (hF461 : Stmt.F461)
    (hF462 : Stmt.F462) (hF464 : Stmt.F464) : Stmt.F440 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Er El hEr hEl α β hI
  let Hv : Vertex → Vertex := fun x => (-x.1, x.2)
  let Hr : Ray → Ray := fun g n => Hv (g n)
  let Hc : Config → Config := fun ω => reflectConfig (rotateConfig (rotateConfig ω))
  let Hs : Slope → Slope := fun ρ => (ρ.comp planeHL)
  have hHs : ∀ ρ u, Hs ρ u = ρ (planeRefl (planeRot (planeRot u))) :=
    fun _ _ => rfl
  let J' : Chart := ⟨Hs J.ρr, Hs J.ρl⟩
  let C' : Canon := {
    G := fun r ω x => Hr (C.G (Hs r) (Hc ω) (Hv x))
    B := fun r ω x y => C.B (Hs r) (Hc ω) (Hv x) (Hv y) }
  obtain ⟨hJ', hI'⟩ := hF460 P hP hμ hQ hJ Hs hHs J' rfl rfl hI
  have hC' : IsCanon P C' := by
    intro r hr
    exact ⟨hF461 P hP hC Hv (fun _ => rfl) Hr (fun _ _ => rfl)
      Hc (fun _ => rfl) Hs hHs C' (fun _ _ _ => rfl) r hr,
      hF462 P hP hC Hv (fun _ => rfl) Hr (fun _ _ => rfl)
      Hc (fun _ => rfl) Hs hHs C' (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) r hr⟩
  refine ⟨J', C', Hs β, Hs α, hJ', hC', hI', ?_⟩
  intro H₀ _
  rw [hF464 P hP hμ hc Hv (fun _ => rfl) Hr (fun _ _ => rfl)
    Hc (fun _ => rfl) Hs hHs C' (fun _ _ _ => rfl) J' rfl rfl Er El hEr hEl H₀]
  have he : Hc = ⇑horizontalConfigEquiv :=
    funext reflectConfig_rotateConfig_rotateConfig
  rw [he]
  exact ((measurePreserving_configMap_gridHRefl hP :
    MeasurePreserving horizontalConfigEquiv P P).measure_preimage_equiv _).symm

end AhlbergHoffman.A2.PartF
