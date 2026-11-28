/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal

/-!
# Assembly of the rotated Palm data

Assemble the transported families,
sites, measure and selection with their measure identities.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- The half-turned data satisfy all Palm specifications. -/
theorem Route.F523 (hF559 : Stmt.F559) (hF561 : Stmt.F561)
    (hF562 : Stmt.F562) (hF563 : Stmt.F563) (hF565 : Stmt.F565) : Stmt.F523 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ q₀ hq₀
  let ι : Config → Config := fun ω => rotateConfig (rotateConfig ω)
  have hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω) := fun _ => rfl
  obtain ⟨C', O', hG, hB, hGp, hGm, hBp, hBm, hGnp, hGnm, hBnp, hBnm, hC', hO'⟩ :=
    hF559 P hP hμ hQ hC hJ hO ι hι
  obtain ⟨X', R', hX', hR', hXe, hRe⟩ :=
    hF561 P hP hμ hQ hC hJ hc H₀ hH₀ hX ι hι C' hG hB
  obtain ⟨hQ', hA'⟩ :=
    hF562 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀ ι hι C' hG hB
  have hsel := (hF563 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀
    ι hι C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe).2
  have hid := hF565 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀
    ι hι C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe rfl rfl
  exact ⟨C', O', X', R', _, _, hC', hO', hA', hX', hR', hQ', hsel, hid⟩

end AhlbergHoffman.A2.PartF
