/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Infra.Excess.Null

/-!
# Divergence of the excess in the form of `PartE.Core`

The almost sure divergence `Φ_{x,P₁} = +∞` on the event `E_{x,P₁}` (`excessEvent`), simultaneously for all roots
`x` and all prefixes `P₁` (the hypothesis `hexc` of `ae_canonicalDiverge_of_excess`). On `E_{x,P₁}` the prefix of
`G_a(x)` of length `|P₁|` differs from `P₁` and `Cyl_x(P₁) ≠ ∅`, so this is `ae_forall_iSup_rayExcess_eq_top`
rewritten through `excessPsi_eq_iSup_rayExcess`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- Divergence of the excess in the form of `PartE.Core` (the hypothesis `hexc` of `ae_canonicalDiverge_of_excess`). -/
theorem ae_excessPhi_eq_top_of_mem_excessEvent (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga : Config → Vertex → Ray} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) (Ωs : Set Config) (Gm Gb : Config → Vertex → Ray) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (P₁ : List Vertex),
      ω ∈ excessEvent Ωs Gm Ga Gb x P₁ → excessPhi Ga ω x P₁ = ⊤ := by
  filter_upwards [ae_forall_iSup_rayExcess_eq_top P hP hGa] with ω h x P₁ hω
  obtain ⟨-, hpair, hne, -⟩ := hω
  have hdist : pathPrefix (Ga ω x) P₁.length ≠ P₁ := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpair
    exact hpair.2.1.2
  have htop := h x P₁ hdist hne
  unfold excessPhi
  simp only [excessPsi_eq_iSup_rayExcess]
  exact htop

end AhlbergHoffman.A2.PartE
