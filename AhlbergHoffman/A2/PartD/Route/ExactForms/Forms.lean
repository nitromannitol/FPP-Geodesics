/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.AdmissibleTree
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.FailureNull
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.TietzeLimit

/-!
# Exact forms of several statements that already have variants

The statements are those of the shared definitions; the earlier variants are stated with temporary
`Draft` copies of the definitions, to which these convert by definitional unfolding.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem card_rays_eq_continuum_iff_exists_admissibleTree_proof2 (ω : Config) :
    Cardinal.mk (rays ω 0) = Cardinal.continuum ↔
      ∃ T : List Bool → List (ℤ × ℤ), IsAdmissibleTree ω T :=
  card_rays_eq_continuum_iff_exists_admissibleTree_proof ω

theorem measure_gapFailureSet_zero_root_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (Q : List (ℤ × ℤ))
    (C : List Connector) (x : ℤ × ℤ) : P (gapFailureSet Ga Gb 0 Q C x) = 0 :=
  measure_mono_null (fun _ hω => hω.2) (measure_fusionFailure_eq_zero P hP 0 Q C x)

theorem measure_gapFailureSet_zero_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (v : ℤ × ℤ)
    (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) : P (gapFailureSet Ga Gb v Q C x) = 0 :=
  measure_mono_null (fun _ hω => hω.2) (measure_fusionFailure_eq_zero P hP v Q C x)

theorem ae_no_fusionFailure_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
      (C : List Connector) (x : ℤ × ℤ), ω ∉ gapFailureSet (G a) (G b) v Q C x := by
  filter_upwards [ae_not_fusionFailure P hP] with ω hω a b _ v Q C x h
  exact hω v Q C x h.2

theorem tendsto_integral_phiK_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) (k : ℕ) :
    Tendsto (fun m => ∫ x, phiK M Gm Ga Gb k x ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 (∫ x, phiK M Gm Ga Gb k x ∂Q)) := by
  have hpos : ∀ m, 0 < (P.prod (uniformBox (L m))) (S m) := fun m =>
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hqs) (hq m)
  exact tendsto_integral_phiK_proof_of P hP hGa hGb hGm M hM H hHm L B hBm S hS hqs hq φ Q hmix
    (fun m => isProbabilityMeasure_empMixture_proof P H hHm B hBm (L (φ m)) (hS (φ m))
      (hpos (φ m)))
    (fun B' hB' => (tendsto_empMixture_marginal_proof P hP H hHm B hBm L hL S hS hqs hq B' hB').comp
      hφ.tendsto_atTop)
    k

end AhlbergHoffman.A2.PartD
