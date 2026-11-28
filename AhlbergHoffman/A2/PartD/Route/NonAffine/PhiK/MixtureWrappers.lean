/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.Calibrated
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture

/-!
# Stationarity and calibrated cocycle of the limit: the exact statements

The `_of` variants of `Route/NonAffine/MixtureLimit/` with the probability of the mixtures and the marginal
convergence supplied by `isProbabilityMeasure_empMixture_proof` and `tendsto_empMixture_marginal_proof`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem isStationaryLaw_of_mixtureLimit_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    IsStationaryLaw P Q :=
  isStationaryLaw_of_mixtureLimit_of
    (fun P _ H hHm B hBm N _ hS hq => isProbabilityMeasure_empMixture_proof P H hHm B hBm N hS hq)
    (fun P _ hP H hHm B hBm L hL S hS _ hqs hq =>
      tendsto_empMixture_marginal_proof P hP H hHm B hBm L hL S hS hqs hq)
    P hP H hHm L hL B hBm S hS hqs hq
    φ hφ Q hmix

theorem isCalibratedGraphLaw_of_mixtureLimit_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    IsCalibratedGraphLaw Q :=
  isCalibratedGraphLaw_of_mixtureLimit_of
    (fun P _ H hHm B hBm N _ hS hq => isProbabilityMeasure_empMixture_proof P H hHm B hBm N hS hq)
    P hP H hHm hH L B hBm hBH S hS hqs hq
    φ Q hmix

end AhlbergHoffman.A2.PartD
