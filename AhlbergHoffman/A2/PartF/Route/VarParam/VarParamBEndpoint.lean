/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# The endpoint cocycles of the variation parametrization

`b_{ρ,0} = B_{ρ+}` and `b_{ρ,𝔏_ρ} = B_{ρ-}`. The rays `G_{ρ±}(0)` belong to `𝒯_ρ` with
`V_ρ(G_{ρ+}(0)) = 0` and `V_ρ(G_{ρ-}(0)) = 𝔏_ρ` (by the endpoint values of the variation); the specification gives `b_{ρ,V_ρ(g)} = B_g`, and the
Busemann function of a ray is unique.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

theorem rayCocycle_eq_of_isBusemann {ω : Config} {g : Ray} (h : g ∈ rays ω (g 0)) {B : Cocycle}
    (hB : IsBusemann ω g B) : rayCocycle ω g h = B := by
  funext x y
  exact tendsto_nhds_unique (isBusemann_rayCocycle h x y) (hB x y)

end VarParamAux

theorem Route.F712 (hF701 : Stmt.F701) (hF704 : Stmt.F704) : Stmt.F712 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint, hF704 P hP hμ hQ hC hJ hO Ms Xint, hD.length,
    hD.at_family] with ω h701 h704 hlen hat
  intro ρ hρ
  obtain ⟨-, -, hx⟩ := h701 ρ hρ
  obtain ⟨hGp, hGm, hBp, hBm⟩ := hx 0
  have hGp' : O.Gp ρ ω 0 ∈ rays ω (O.Gp ρ ω 0 0) := by rw [hGp.1]; exact hGp
  have hGm' : O.Gm ρ ω 0 ∈ rays ω (O.Gm ρ ω 0 0) := by rw [hGm.1]; exact hGm
  obtain ⟨hL0, hLv⟩ := hlen ρ hρ
  obtain ⟨hv0, hvL⟩ := h704 ρ hρ 0
  constructor
  · rw [hat ρ hρ _ (Gp_mem_varFamily 0 hGp') 0 ⟨le_rfl, hL0⟩ (by rw [hv0, ENNReal.ofReal_zero])]
    exact VarParamAux.rayCocycle_eq_of_isBusemann _ hBp
  · rw [hat ρ hρ _ (Gm_mem_varFamily 0 hGm') (D.L ω ρ) ⟨hL0, le_rfl⟩ (by rw [hvL, hLv])]
    exact VarParamAux.rayCocycle_eq_of_isBusemann _ hBm

end AhlbergHoffman.A2.PartF
