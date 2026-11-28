/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusReflection

/-!
# Right anchoring: boundary divergence by reflection

Apply the left-anchored statement to the reflected data, with the
anchoring transported by the reflection; the minus excess of `G_{ρ+}(x)` is the plus excess of the reflected
ray `G'_{Hρ-}(Hx)`.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux TwoSidedAux AnchoredExcessAux

theorem Route.F630 (hF629 : Stmt.F629) (hF602 : Stmt.F602) (hF603 : Stmt.F603) : Stmt.F630 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  have hHv : ∀ x : Vertex, gridHRefl x = (-x.1, x.2) := gridHRefl_apply
  have hHr : ∀ g n, horizontalRay g n = gridHRefl (g n) := fun _ _ => rfl
  have hHc : ∀ ω, PartA.configMap gridHRefl ω = reflectConfig (rotateConfig (rotateConfig ω)) :=
    fun ω => (reflectConfig_rotateConfig_rotateConfig ω).symm
  have hHs : ∀ ρ u, horizontalSlope ρ u = ρ (planeRefl (planeRot (planeRot u))) := fun _ _ => rfl
  obtain ⟨J', C', O', hJl, hJr, _, _, hp, hm, hbp, hbm, _, _, _, _, hJ', hC', hO'⟩ :=
    hF602 P hP hμ hQ hC hJ hO gridHRefl hHv horizontalRay hHr
      (PartA.configMap gridHRefl) hHc horizontalSlope hHs
  have hmp := measurePreserving_configMap_gridHRefl hP
  filter_upwards [hmp.quasiMeasurePreserving.ae
      (hF629 P hP hμ hQ hC' hJ' hO' hc A₀ Ms hMs hA₀),
    hF603 P hP hμ hQ hC hJ hO gridHRefl hHv horizontalRay hHr
      (PartA.configMap gridHRefl) hHc horizontalSlope hHs J' O' hJl hJr hp hm hbp hbm Ms]
    with ω hdiv hanchor
  intro x ρ ha hne h
  have ha' := (hanchor x ρ).mp ha
  have hp' : O'.Gp (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) =
      horizontalRay (O.Gm ρ ω x) := by
    simpa only [horizontalSlope_involutive, configMap_gridHRefl_gridHRefl, gridHRefl_gridHRefl]
      using hp (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x)
  have hm' : O'.Gm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) =
      horizontalRay (O.Gp ρ ω x) := by
    simpa only [horizontalSlope_involutive, configMap_gridHRefl_gridHRefl, gridHRefl_gridHRefl]
      using hm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x)
  have hne' : O'.Gp (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) ≠
      O'.Gm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) := by
    rw [hp', hm']
    intro he
    apply hne
    have := congrArg horizontalRay he
    rw [horizontalRay_involutive, horizontalRay_involutive] at this
    exact this.symm
  have key : ∀ (g' : Ray)
      (_ : O'.Gm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) = g')
      (hg' : g' ∈ rays (PartA.configMap gridHRefl ω) (gridHRefl x)),
      canonExcessPlus O' (PartA.configMap gridHRefl ω) (gridHRefl x) (horizontalSlope ρ) g' hg' =
        ⊤ := by
    rintro g' rfl hg'
    exact hdiv (gridHRefl x) (horizontalSlope ρ) ha' hne' hg'
  rw [← canonExcess_reflect hp' (O.Gp ρ ω x) h]
  exact key _ hm' _

end AhlbergHoffman.A2.PartF
