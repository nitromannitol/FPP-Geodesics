/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartA.FixedSlope.WitnessAux

/-!
# Detour window selection

Select on the Borel restrictions supplied by the measurability of the detour windows,
then remove their common null exceptional event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace DetourAux

/-- Selection from a relation Borel on a full event. -/
theorem select_on_full_event (P : Measure Config) [IsProbabilityMeasure P]
    (E : Set (Config × (ℤ → Vertex))) {Ω : Set Config} (hΩ : MeasurableSet Ω)
    (hΩ1 : P Ω = 1) (hE : MeasurableSet (E ∩ Prod.fst ⁻¹' Ω)) :
    ∃ f : Config → ℤ → Vertex, AEMeasurable f P ∧
      ∀ᵐ ω ∂P, ω ∈ Prod.fst '' E → (ω, f ω) ∈ E := by
  obtain ⟨f, hf, hsel⟩ := (PartA.exists_aemeasurable_fixed_witness P _ hE).2
  refine ⟨f, hf, ?_⟩
  have hfull : ∀ᵐ ω ∂P, ω ∈ Ω := (mem_ae_iff_prob_eq_one hΩ).2 hΩ1
  filter_upwards [hfull, hsel] with ω hω hs hex
  obtain ⟨⟨ω', q⟩, hq, heq⟩ := hex
  have hw : ω' = ω := heq
  subst ω'
  exact (hs ⟨q, hq, hω⟩).1

end DetourAux

/-- Almost everywhere selectors for both detour window relations. -/
theorem Route.F411 (hF410 : Stmt.F410) : Stmt.F411 := by
  intro P _ hP μ hμ Q hQ J hJ α β hI Pstar hPstar t₀ δ₀ γ hc M hM E₁ E₂ hE₁ hE₂
  obtain ⟨⟨Ω, hΩ, hΩ1, h1, h2⟩, -⟩ :=
    hF410 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂
  obtain ⟨qs, hqs, hs⟩ := DetourAux.select_on_full_event P E₁ hΩ hΩ1 h1
  obtain ⟨qo, hqo, ho⟩ := DetourAux.select_on_full_event P E₂ hΩ hΩ1 h2
  exact ⟨qs, qo, hqs, hqo, hs.and ho⟩

end AhlbergHoffman.A2.PartF
