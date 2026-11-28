/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Limit

/-!
# Interior tight rays at closure parameters

Besides the usual hypotheses, the statement takes the coalescence of the two boundary families (the
`IsCoalescingFamily` part of the canonical-family hypotheses) and the conclusions on inward prefix
density (`InwardAt`) and cofinality (`CofinalAt`).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

theorem ae_exists_interiorTightRay_at_param
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCoalescingFamily P Ga) (hGb : IsCoalescingFamily P Gb)
    (hinward : ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) → InwardAt ω Ga Gb)
    (hcofinal : ∀ᵐ ω ∂P, CofinalAt ω Ga Gb)
    {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray}
    {Ba Bb : Config → Cocycle}
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω)
      (Ba ω) (Bb ω)) :
    ∀ᵐ ω ∂P, ∀ t ∈ closure (Set.range (τ ω)), t ∈ Set.Ioo 0 (L ω) →
      ∀ x, ∃ g, Interior Ga Gb ω x g ∧ TightFor ω (B ω t) g := by
  filter_upwards [ae_isMetricConfig P hP, hGa.2.1, hGb.2.1, hGa.2.2.2, hGb.2.2.2,
    hinward, hcofinal, hpath] with ω hω hA hB hcA hcB hinw hcof hp t htcl ht x
  exact exists_interiorTightRay_of_param hω hA hB hcA hcB
    (hinw ⟨_, _, (hp.selected_interior 0).2⟩) hcof hp htcl ht x

end AhlbergHoffman.A2.PartB.CornerFlux
