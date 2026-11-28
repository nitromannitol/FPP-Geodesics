/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.S23S24.Count
public import AhlbergHoffman.A2.PartD.Route.Psi.S23S24.Average

/-!
# The counting bound for the hit set
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartD

theorem hitSet_card_le_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (hgood : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (hlt : ∀ᵐ ω ∂P, EndsLT (Gm ω 0) (a0 ω) (b0 ω))
    (k : ℕ) (hk : 1 ≤ k) (α ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    (∀ᵐ ω ∂P, ∀ U ∈ boxFinset N,
      ((hitSet M Gm a0 b0 K0 k α ε N ω U).card : ℝ) ≤ 2 * ε * 4 ^ k * (boxFinset N).card) ∧
    (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N p.1 p.2} ≤
      ENNReal.ofReal (2 * ε * 4 ^ k) :=
  ⟨ae_card_hitSet_le P hP hGm M hM a0 b0 K0 hgood hlt k hk α ε hε N,
    prod_uniformBox_zero_mem_hitSet_le P hP hGm M hM a0 b0 K0 ha0 hb0 hK0 hgood hlt k hk α ε hε N⟩

end AhlbergHoffman.A2.PartD
