/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.CutMassEndpoint
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.PhiKLimit
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.PhiKSqueeze

/-!
# The limit of the mean cut mass (exact form)

Combines the limit of the test functions and of the exceptional sets in `tendsto_integral_cutMass_endpoint_of`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- **The limit of the mean cut mass**: along the subsequence,
`∫ M_0^{ω̃}[Γ⋆, end 𝒢̃(0)] dQ_m^# → c_a + λ̄ (c_b - c_a)` with `λ̄ = Q^#(R = b)` (off `bad_k` the integrand differs
from `Φ_k` by at most `η_{a,k} + η_{b,k}` by the squeeze; on `bad_k` both lie in `[0, 1]`; the limit of the test
functions, the exceptional sets and the squeeze error, and the open-set statement for weak limits for the
complements). -/
theorem tendsto_integral_cutMass_endpoint_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q)
    (hst : IsStationaryLaw P Q) (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) =
        P B' * Q {p | slopeCoords (R p) ∈ T})
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)) :
    Tendsto (fun m => ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) := by
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      hst.1]
    exact measure_univ⟩
  exact tendsto_integral_cutMass_endpoint_of P hP hab hGa hGb hGm M hM H hHm hH L hL B hBm hBH S hS hqs hq φ hφ Q hmix hst R
    (tendsto_integral_phiK_limit_proof P hP hab hGa hGb hGm hne M hM Q hst.1 R hRm hRind hRab)
    (limsup_empMixture_badK_le_proof P hP hab hGa hGb hGm H hHm L hL B hBm S hS hqs hq φ hφ Q hmix
      (hRab.mono fun p hp => hp.imp (fun h => h.2) (fun h => h.2)))

end AhlbergHoffman.A2.PartD
