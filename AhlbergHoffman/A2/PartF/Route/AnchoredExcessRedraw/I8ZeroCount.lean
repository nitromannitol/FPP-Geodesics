/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingOutput
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartB.TransferAux.Heavy

/-!
# Resampling count for anchored events

The retained last-visit bound used by the jump-selected resampling count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

/-- A box edge of an injective ray precedes its last visit. -/
theorem outputCondition_of_index_bound {O : OneSided} {ρ : Slope} {ω : Config}
    (hω : IsMetricConfig ω) (hg : O.Gp ρ ω 0 ∈ rays ω 0) {n : ℕ} {L : ℝ} {e : Edge}
    (he : PartD.RayUsesEdge (O.Gp ρ ω 0) e) (hin : PartB.IsBoxEdge (2 * n) e)
    (hlen : ∀ j, max |(O.Gp ρ ω 0 j).1| |(O.Gp ρ ω 0 j).2| ≤ ((2 * n : ℕ) : ℤ) →
      (j : ℝ) ≤ 2 * L * n) : outputCondition O 0 L n e ω ρ := by
  obtain ⟨j, hj⟩ := PartA.exists_isLastVisit_of_injective
    (R418.isRay_injective_of_pos hω.1 hg.2) (by simp [hg.1]) (n := 2 * n)
  obtain ⟨i, hi⟩ := he
  have hib := hin (O.Gp ρ ω 0 (i + 1)) (by rw [← hi]; exact Sym2.mem_mk_right _ _)
  have hij : i < j := by
    by_contra h
    exact (not_lt_of_ge hib) (hj.2 (i + 1) (by omega))
  exact ⟨j, hj, hlen j hj.1, i, hij, hi⟩

end AnchoredExcessRedrawAux
end AhlbergHoffman.A2.PartF
