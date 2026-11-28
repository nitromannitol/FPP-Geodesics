/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Ends

/-!
# Transport of the Palm counting formula

Substitute the configuration involution and reindex the
counting sum by the slope involution. The argument applies to arbitrary integrands.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Reindex a set by an involution carrying its membership predicate. -/
def subtypeEquivOfInvolution {α : Type*} (s : α → α) (hs : Function.Involutive s)
    {A B : Set α} (h : ∀ a, a ∈ A ↔ s a ∈ B) : A ≃ B where
  toFun a := ⟨s a, (h a).1 a.2⟩
  invFun b := ⟨s b, (h (s b)).2 (by rw [hs]; exact b.2)⟩
  left_inv a := Subtype.ext (hs a)
  right_inv b := Subtype.ext (hs b)

/-- The counting-integral formula transports under measurable configuration and slope involutions. -/
theorem counting_formula_map_involutions
    {P : Measure Config} {Q₀ : Measure (Config × Slope)}
    {S S' : Config → Set Slope} {A A' : Set Config}
    (e : Config ≃ᵐ Config) (he : Function.Involutive e) (hp : MeasurePreserving e P P)
    (s : Slope ≃ᵐ Slope) (hs : Function.Involutive s)
    (hS : ∀ᵐ ω ∂P, ∀ ρ, ρ ∈ S' ω ↔ s ρ ∈ S (e ω))
    (hA : ∀ᵐ ω ∂P, ω ∈ A' ↔ e ω ∈ A)
    (hQ : ∀ F : Set (Config × Slope), MeasurableSet F →
      Q₀ F = ∫⁻ ω, ∑' ρ : S ω,
        F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope)) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) :
    (∀ F : Set (Config × Slope), MeasurableSet F →
      (Measure.map (fun z : Config × Slope => (e z.1, s z.2)) Q₀) F =
      ∫⁻ ω, ∑' ρ : S' ω,
        F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope)) *
        A'.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) ∧ P A' = P A := by
  classical
  have hm : Measurable (fun z : Config × Slope => (e z.1, s z.2)) :=
    (e.measurable.comp measurable_fst).prodMk (s.measurable.comp measurable_snd)
  constructor
  · intro F hF
    rw [Measure.map_apply hm hF, hQ _ (hF.preimage hm)]
    rw [← hp.lintegral_comp_emb e.measurableEmbedding]
    apply lintegral_congr_ae
    filter_upwards [hS, hA] with ω hSω hAω
    let eqv : S' ω ≃ S (e ω) := subtypeEquivOfInvolution s hs hSω
    rw [← Equiv.tsum_eq eqv]
    apply tsum_congr
    intro ρ
    have hi : A.indicator (fun _ => (1 : ℝ≥0∞)) (e ω) =
        A'.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      by_cases h : ω ∈ A'
      · simp only [indicator_of_mem h, indicator_of_mem (hAω.1 h)]
      · simp only [indicator_of_notMem h, indicator_of_notMem (mt hAω.2 h)]
    rw [hi]
    congr 1
    change (F.preimage (fun z : Config × Slope => (e z.1, s z.2))).indicator
      (fun _ => (1 : ℝ≥0∞)) (e ω, s ρ) = F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, ρ)
    rw [indicator_apply, indicator_apply]
    simp only [mem_preimage, he ω, hs (ρ : Slope)]
  · calc
      P A' = P (e ⁻¹' A) := measure_congr (hA.mono fun _ h => propext h)
      _ = P A := by
        have ht := e.measurableEmbedding.map_apply P A
        rw [hp.map_eq] at ht
        exact ht.symm

end NoExtremalAux

/-- The reflected Palm measure and positivity are transported by the reflection. -/
theorem Route.F568 (hF463 : Stmt.F463) : Stmt.F568 := by
  intro P _ hP μ hμ Q _ C _ J _ t₀ δ₀ γ hc H₀ _ hpos Q₀ hQ₀
    Hv hHv Hr hHr Hc hHc Hs hHs J' hl hr C' hG _
  have hHs' : ∀ ρ u, Hs ρ u = ρ (TwoSidedAux.planeH u) := hHs
  obtain ⟨hv, -, hc'⟩ := TwoSidedAux.reflData_eq hHv hHr hHc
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
  have hzero : Hv 0 = 0 := by rw [hv]; rfl
  have hcov := fun ω => hF463 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hG J' hl hr ω 0
  have hS : ∀ᵐ ω ∂P, ∀ ρ, ρ ∈ heavyBigeoSlopes μ J' t₀ ω 0 ↔
      s ρ ∈ heavyBigeoSlopes μ J t₀ (e ω) 0 := by
    exact ae_of_all _ fun ω ρ => by
      dsimp only [e, s]
      rw [MeasurableEquiv.ofInvolutive_apply, MeasurableEquiv.ofInvolutive_apply]
      simpa only [hzero] using (hcov ω).2.1 ρ
  have hA : ∀ᵐ ω ∂P, ω ∈ heavyEventA μ C' J' t₀ (H₀ : ℝ) 0 ↔
      e ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0 := by
    exact ae_of_all _ fun ω => by
      dsimp only [e]
      rw [MeasurableEquiv.ofInvolutive_apply]
      simpa only [hzero] using (hcov ω).2.2.1 (H₀ : ℝ)
  obtain ⟨hmap, hmeasure⟩ := NoExtremalAux.counting_formula_map_involutions e hinv hmp s hs hS hA hQ₀
  exact ⟨hmap, hmeasure ▸ hpos⟩

end AhlbergHoffman.A2.PartF
