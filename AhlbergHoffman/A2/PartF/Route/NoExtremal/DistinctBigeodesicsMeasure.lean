/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusPalm
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Outer measure identities for transported Palm data

Lift full configuration
events through the absolutely continuous Palm marginal and transport arbitrary sets.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- A configuration-a.e. set identity gives an outer measure identity under an involution. -/
theorem measure_map_prod_involution_congr
    {P : Measure Config} {ν : Measure (Config × Slope)}
    (e : Config ≃ᵐ Config) (he : Function.Involutive e) (hp : MeasurePreserving e P P)
    (s : Slope ≃ᵐ Slope) (hs : Function.Involutive s)
    (hac : Measure.map Prod.fst ν ≪ P) {A B : Set (Config × Slope)}
    (h : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ A ↔ (e ω, s ρ) ∈ B) :
    Measure.map (fun z : Config × Slope => (e z.1, s z.2)) ν A = ν B := by
  let f : (Config × Slope) ≃ᵐ (Config × Slope) := e.prodCongr s
  change Measure.map f ν A = ν B
  rw [f.map_apply]
  apply measure_congr
  have ht := hp.quasiMeasurePreserving.ae h
  have hl := ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le ht)
  filter_upwards [hl] with z hz
  rcases z with ⟨ω, ρ⟩
  change ((e ω, s ρ) ∈ A) = ((ω, ρ) ∈ B)
  exact propext (by simpa only [he ω, hs ρ] using hz (s ρ))

end NoExtremalAux

/-- Half-turn transport of the internal and end-set events. -/
theorem Route.F565 (hF560 : Stmt.F560) (hF563 : Stmt.F563)
    (hF564 : Stmt.F564) (hF506 : Stmt.F506) : Stmt.F565 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ q₀ hq₀
    ι hι C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm X' hX' R' hR' hXe hRe
    q₀' hqeq Q₀' hQeq
  have hinv := NoExtremalAux.halfTurn_involutive hι
  have hmp := NoExtremalAux.halfTurn_preserving hP hι
  let e : Config ≃ᵐ Config := MeasurableEquiv.ofInvolutive ι hinv hmp.measurable
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have hi := (hF560 P hP hμ hQ hC hJ hO hc H₀ hH₀ ι hι C' hG hB
    O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm).2
  have hx := (hF563 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ ι hι C' hG hB
    O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe).1
  have hn := hF564 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ ι hι C' hG hB
    O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe hqeq
  rw [hQeq]
  have transport := fun {A B : Set (Config × Slope)} =>
    NoExtremalAux.measure_map_prod_involution_congr e hinv hmp
      (MeasurableEquiv.refl Slope) (fun _ => rfl) hac (A := A) (B := B)
  refine ⟨transport ?_, transport ?_, (fun σ => transport ?_), (fun σ => transport ?_)⟩
  · filter_upwards [hi] with ω hω ρ
    exact (hω.2.2.2 ρ).2.1
  · filter_upwards [hi] with ω hω ρ
    exact (hω.2.2.2 ρ).2.2
  · filter_upwards [hx, hn] with ω hx hn ρ
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨(hx ρ).1 hz, (hn ρ hz σ).1 ▸ hc⟩
    · rintro ⟨hz, hc⟩
      have hz' := (hx ρ).2 hz
      exact ⟨hz', (hn ρ hz' σ).1.symm ▸ hc⟩
  · filter_upwards [hx, hn] with ω hx hn ρ
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨(hx ρ).1 hz, (hn ρ hz σ).2 ▸ hc⟩
    · rintro ⟨hz, hc⟩
      have hz' := (hx ρ).2 hz
      exact ⟨hz', (hn ρ hz' σ).2.symm ▸ hc⟩

/-- Reflection transport of the internal and end-set events. -/
theorem Route.F571 (hF566 : Stmt.F566) (hF569 : Stmt.F569)
    (hF570 : Stmt.F570) (hF506 : Stmt.F506) : Stmt.F571 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ q₀ hq₀
    Hv hHv Hr hHr Hc hHc Hs hHs J' hl hr C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm
    X' hX' R' hR' hXe hRe q₀' hqeq Q₀' hQeq
  have hHs' : ∀ ρ u, Hs ρ u = ρ (TwoSidedAux.planeH u) := hHs
  obtain ⟨-, -, hc'⟩ := TwoSidedAux.reflData_eq hHv hHr hHc
  have hmp : MeasurePreserving Hc P P := by
    rw [hc']
    exact TwoSidedAux.measurePreserving_configMap_gridHRefl hP
  have hinv : Function.Involutive Hc := by
    intro ω
    rw [hc', TwoSidedAux.configMap_gridHRefl_gridHRefl]
  let e : Config ≃ᵐ Config := MeasurableEquiv.ofInvolutive Hc hinv hmp.measurable
  have hs : Function.Involutive Hs := TwoSidedAux.Hs_Hs hHs'
  have hsm : Measurable Hs := by
    have he : Hs = fun ρ : Slope => ρ.comp TwoSidedAux.planeHL :=
      funext fun ρ => ContinuousLinearMap.ext fun u => hHs' ρ u
    rw [he]
    exact ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip TwoSidedAux.planeHL).continuous.measurable
  let s : Slope ≃ᵐ Slope := MeasurableEquiv.ofInvolutive Hs hs hsm
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have hi := hF566 P hP hμ hQ hC hJ hO hc H₀ hH₀ Hv hHv Hr hHr Hc hHc Hs hHs
    J' hl hr C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm
  have hx := (hF569 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ Hv hHv Hr hHr Hc hHc Hs hHs
    J' hl hr C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe).1
  have hn := hF570 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ Hv hHv Hr hHr Hc hHc Hs hHs
    J' hl hr C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm hX' hR' hXe hRe hqeq
  rw [hQeq]
  have transport := fun {A B : Set (Config × Slope)} =>
    NoExtremalAux.measure_map_prod_involution_congr e hinv hmp s hs hac (A := A) (B := B)
  refine ⟨transport ?_, transport ?_, (fun σ => transport ?_), (fun σ => transport ?_)⟩
  · exact ae_of_all _ fun ω ρ => (hi ω ρ).2.1
  · exact ae_of_all _ fun ω ρ => (hi ω ρ).2.2
  · filter_upwards [hx, hn] with ω hx hn ρ
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨(hx ρ).1 hz, (hn ρ hz σ).1 ▸ hc⟩
    · rintro ⟨hz, hc⟩
      have hz' := (hx ρ).2 hz
      exact ⟨hz', (hn ρ hz' σ).1.symm ▸ hc⟩
  · filter_upwards [hx, hn] with ω hx hn ρ
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨(hx ρ).1 hz, (hn ρ hz σ).2 ▸ hc⟩
    · rintro ⟨hz, hc⟩
      have hz' := (hx ρ).2 hz
      exact ⟨hz', (hn ρ hz' σ).2.symm ▸ hc⟩

end AhlbergHoffman.A2.PartF
