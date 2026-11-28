/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

public import AhlbergHoffman.A2.PartF.Route.Anchoring.AnchoredInJumpReflect

/-!
# Right anchored global coalescence by reflection

Apply the left anchored statement to the reflected data,
transport anchoring by the reflection, and undo the reflection on the common tails.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

open AnchoringAux TwoSidedAux in
/-- Reflection transports left anchored coalescence to the right side. -/
theorem Route.F653 (hF652 : Stmt.F652) (hF602 : Stmt.F602) (hF603 : Stmt.F603) : Stmt.F653 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  let Hv : Vertex → Vertex := fun x => (-x.1, x.2)
  let Hr : Ray → Ray := fun g n => Hv (g n)
  let Hc : Config → Config := fun ω => reflectConfig (rotateConfig (rotateConfig ω))
  let Hs : Slope → Slope := fun ρ => ρ.comp planeHL
  have hHv : ∀ x, Hv x = (-x.1, x.2) := fun _ => rfl
  have hHr : ∀ g n, Hr g n = Hv (g n) := fun _ _ => rfl
  have hHc : ∀ ω, Hc ω = reflectConfig (rotateConfig (rotateConfig ω)) := fun _ => rfl
  have hHs : ∀ ρ u, Hs ρ u = ρ (planeRefl (planeRot (planeRot u))) := fun _ _ => rfl
  obtain ⟨J', C', O', hJl, hJr, _, _, hGp, hGm, hBp, hBm, _, _, _, _, hJ', hC', hO'⟩ :=
    hF602 P hP hμ hQ hC hJ hO Hv hHv Hr hHr Hc hHc Hs hHs
  have heq := hF603 P hP hμ hQ hC hJ hO Hv hHv Hr hHr Hc hHc Hs hHs
    J' O' hJl hJr hGp hGm hBp hBm Ms
  have hplus := hF652 P hP hμ hQ hC' hJ' hO' hc A₀ Ms hMs hA₀
  filter_upwards [heq, (measurePreserving_Hc hP hHc).quasiMeasurePreserving.ae hplus]
    with ω he hp ρ hρ hi ha
  have har : ∀ x : Vertex, IsAnchoredLeft P μ J' O' Ms (Hc ω) x (Hs ρ) := by
    intro x
    have h := (he (Hv x) ρ).1 (ha (Hv x))
    simpa only [Hv_Hv hHv] using h
  have hh := har 0
  have hg := hp (Hs ρ) hh.1 hh.2.1 har
  intro x y
  obtain ⟨i, j, ht⟩ := hg (Hv x) (Hv y)
  refine ⟨i, j, fun k => ?_⟩
  have ht' := ht k
  rw [hGp, hGp, Hs_Hs (show ∀ ρ u, Hs ρ u = ρ (planeH u) from hHs),
    Hc_Hc hHc, Hv_Hv hHv, Hv_Hv hHv] at ht'
  exact (Function.LeftInverse.injective (Hv_Hv hHv)) ht'

end AhlbergHoffman.A2.PartF
