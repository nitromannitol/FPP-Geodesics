/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

/-!
# Reference divergence

Apply root independence to both nodes of the split.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedDriftAux

/-- Environmental almost-sure facts lift through the marked current. -/
theorem ae_env_of_current {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hM : IsMarkedCurrent P μ J O Ms Xb D M) {p : Config → Prop}
    (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), p ξ.ω := by
  obtain ⟨E, hE, hmE, hsub⟩ := hp.exists_measurable_mem
  have hf : ∀ᵐ ξ ∂M, ξ.ω ∈ E := by
    apply MarkedCrossingAux.ae_mem_of_markedCurrent hM
      (hmE.preimage (MarkedCrossingAux.measurable_marked_coord D).fst)
    filter_upwards [hE] with ω hω
    intro ξ heq _
    change ξ.ω ∈ E
    rw [heq]
    exact hω
  filter_upwards [ae_restrict_of_ae hf] with ξ hξ
  exact hsub _ hξ

end MarkedDriftAux

theorem Route.F837 (hF835 : Stmt.F835) (hF727 : Stmt.F727) : Stmt.F837 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have hr := MarkedDriftAux.ae_env_of_current hM
    (hF727 P hP hμ hQ hC hJ hO Ms Xb D hD)
  have hs := (hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM).2
  intro ι
  filter_upwards [hr, hs] with ξ hr hs
  intro hξ hl hu x
  have hgood : ξ ∈ markedGood P μ C J O Ms Xb D G := by
    cases ι with
    | false => exact hξ.1
    | true => exact hξ.1
  have hρ := hgood.1.1.2.1
  have hm := hr ξ.ρ hρ _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl).1
  have hp := hr ξ.ρ hρ _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).1
  cases ι with
  | false =>
    obtain ⟨hmn, hpn⟩ := hs hξ hl hu
    exact ⟨hm.2.mp hmn x, hp.2.mp hpn x⟩
  | true =>
    obtain ⟨_, _, hmn, hpn⟩ := hξ.2
    exact ⟨hm.1.mp hmn x, hp.1.mp hpn x⟩

end AhlbergHoffman.A2.PartF
