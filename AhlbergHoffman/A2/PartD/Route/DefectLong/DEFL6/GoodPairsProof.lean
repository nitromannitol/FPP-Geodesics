/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.GoodPairs
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.RestrictedFinite

/-!
# Good site pairs on the joining

The statement of `ae_good_site_pairs_proof`, proved from the recurrence argument and the finiteness of the
intersection of restricted rays.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem ae_good_site_pairs_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), ¬ Coalesce (G q.1 0) (G q.2 0) → ∀ σ : Bool, ∃ i j : ℤ,
      (if σ then i < j else j < i) ∧
        ¬ ∃ z, z ∈ range (R q.1 i) ∧ z ∈ range (R q.1 j) ∧ z ∈ range (R q.2 i) ∧ z ∈ range (R q.2 j) :=
  ae_good_site_pairs_of P hn t hR hκ (ae_range_inter_finite P hP t hR hκ)

end AhlbergHoffman.A2.PartD
