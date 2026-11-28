/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Ends

/-!
# Reflection of Palm data

Assemble the reflected chart, sites, selection and measure.
All inputs from the rest of the proof are explicit conditional hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Assemble the reflected Palm data. -/
theorem Route.F524 (hF602 : Stmt.F602) (hF567 : Stmt.F567)
    (hF568 : Stmt.F568) (hF569 : Stmt.F569) (hF571 : Stmt.F571) : Stmt.F524 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ q₀ hq₀
  let Hv : Vertex → Vertex := fun x => (-x.1, x.2)
  let Hr : Ray → Ray := fun g n => Hv (g n)
  let Hc : Config → Config := fun ω => reflectConfig (rotateConfig (rotateConfig ω))
  let Hs : Slope → Slope := fun ρ => ρ.comp TwoSidedAux.planeHL
  have hHs : ∀ ρ u, Hs ρ u = ρ (planeRefl (planeRot (planeRot u))) := fun _ _ => rfl
  obtain ⟨J', C', O', hl, hr, hG, hB, hp, hm, hbp, hbm, hnp, hnm, hbnp, hbnm,
    hJ', hC', hO'⟩ := hF602 P hP hμ hQ hC hJ hO
      Hv (fun _ => rfl) Hr (fun _ _ => rfl) Hc (fun _ => rfl) Hs hHs
  obtain ⟨X', R', hX', hR', hx, hr'⟩ := hF567 P hP hμ hQ hC hJ hc H₀ hH₀ hX
    Hv (fun _ => rfl) Hr (fun _ _ => rfl) Hc (fun _ => rfl) Hs hHs J' hl hr C' hG hB
  obtain ⟨hQ', hA'⟩ := hF568 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
    Hv (fun _ => rfl) Hr (fun _ _ => rfl) Hc (fun _ => rfl) Hs hHs J' hl hr C' hG hB
  have hsel := (hF569 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀
    Hv (fun _ => rfl) Hr (fun _ _ => rfl) Hc (fun _ => rfl) Hs hHs J' hl hr C' hG hB O'
    hp hm hbp hbm hnp hnm hbnp hbnm hX' hR' hx hr').2
  have hid := hF571 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀
    Hv (fun _ => rfl) Hr (fun _ _ => rfl) Hc (fun _ => rfl) Hs hHs J' hl hr C' hG hB O'
    hp hm hbp hbm hnp hnm hbnp hbnm hX' hR' hx hr' rfl rfl
  exact ⟨J', C', O', X', R', _, _, hJ', hC', hO', hA', hX', hR', hQ', hsel, hid⟩

end AhlbergHoffman.A2.PartF
