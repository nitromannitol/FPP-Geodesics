/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms2
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.Endpoint
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Fibers.Endpoints
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.SlopeOfLaw
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.MixtureFlow
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.MixtureWrappers
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixtureLimit
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2

/-!
# The concentration limit from the chain of weak-limit statements

`concLimit_of_chain` produces `ConcLimit` (the interface of `NonAffineTailAux`) from the `_proof` forms of the
statements on the weak limit of the mixtures (its stationarity, calibrated cocycle, order, slope, disintegration
and mean slope), the flow identity in the mixture, the limit of the mean cut mass and the mean gap mass.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem concLimit_of_chain (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) :
    ConcLimit P M Gm H B a b Es Lam l₁ l₂
      ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))
      ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) := by
  intro L hL hEΛ S0 hS0 hSE0 qs hqs hq0
  have key : ∀ (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
      (hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es) (hSN : ∀ m, S m ⊆ univ ×ˢ ↑(boxFinset (L m)))
      (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ ∈ Icc
        ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))
        ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))),
        Tendsto (fun m => ((P.prod (uniformBox (L (φ m)))) (S (φ m))).toReal⁻¹ *
          ∫ p in S (φ m), cellMass M (Gm p.1 0) (L (φ m)) p.1 p.2 0 (H p.1 0)
            ∂(P.prod (uniformBox (L (φ m))))) atTop (𝓝 ℓ) := by
    intro S hS hSE hSN hq
    obtain ⟨hgapeq, hgappos⟩ := integral_cutMass_gap_proof P hP hab hGa hGb hGm hne M hM
    have hΔ : 0 ≤ (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) := by
      rw [hgapeq]; exact hgappos.le
    obtain ⟨φ, hφ, Q, hQ, hmix⟩ := exists_mixtureLimit_proof P hP H hHm hH
      L B hBm hBH S hS hqs hq
    have hst := isStationaryLaw_of_mixtureLimit_proof P hP H hHm L hL B hBm S hS hqs hq φ hφ Q hmix
    have hcal := isCalibratedGraphLaw_of_mixtureLimit_proof P hP H hHm hH L B hBm
      hBH S hS hqs hq φ Q hmix
    have hbrk := ae_endsIcc_of_mixtureLimit_proof P hP hab hGa hGb hGm H hHm hH L hL B hBm hBH S hS hqs hq φ hφ Q hmix
    obtain ⟨R, hRm, hRinv, hRasym, hRmean, hRind⟩ := exists_slope_of_stationaryLaw_proof P hP Q hst hcal
    have hRab := ae_slope_eq_endpoints_proof P hP hab hGa hGb Q hst hcal hbrk R hRm hRinv hRasym hRind
    have hlam := measure_slope_eq_mem_Icc_proof P hP hab H hHm L hL B hBm hBH Es hEs
      Lam hLam l₁ l₂ hEΛ S hS hSE hqs hq φ hφ Q hmix hst R hRm hRab hRmean
    have hlim := tendsto_integral_cutMass_endpoint_proof P hP hab hGa hGb hGm hne M hM H hHm hH L hL B
      hBm hBH S hS hqs hq φ hφ Q hmix hst R hRm hRind hRab
    have hident : ∀ m, ((P.prod (uniformBox (L (φ m)))) (S (φ m))).toReal⁻¹ *
        ∫ p in S (φ m), cellMass M (Gm p.1 0) (L (φ m)) p.1 p.2 0 (H p.1 0)
          ∂(P.prod (uniformBox (L (φ m)))) =
        ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
          ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) := fun m =>
      integral_cellMass_eq_integral_empMixture_proof P hP hGm M hM H hHm hH B hBm hBH
        (L (φ m)) (hS _) (hSN _)
        ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))
    refine ⟨φ, hφ, (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)), ⟨?_, ?_⟩, ?_⟩
    · have := mul_le_mul_of_nonneg_right hlam.1 hΔ
      linarith
    · have := mul_le_mul_of_nonneg_right hlam.2 hΔ
      linarith
    · simpa only [hident] using hlim

  have hnull : ∀ m, (P.prod (uniformBox (L m))) (univ ×ˢ (boxFinset (L m) : Set (ℤ × ℤ))ᶜ) = 0 := by
    intro m
    rw [Measure.prod_prod]
    have : uniformBox (L m) (boxFinset (L m) : Set (ℤ × ℤ))ᶜ = 0 := by
      simp [uniformBox, Measure.smul_apply, Measure.coe_finsetSum]
    rw [this, mul_zero]
  set S : ℕ → Set (Config × (ℤ × ℤ)) := fun m => S0 m ∩ univ ×ˢ ↑(boxFinset (L m)) with hSdef
  have hae : ∀ m, S m =ᵐ[P.prod (uniformBox (L m))] S0 m := by
    intro m
    rw [ae_eq_set]
    refine ⟨measure_mono_null (t := ∅) (fun p hp => absurd hp.1.1 hp.2) measure_empty, measure_mono_null (fun p hp => ?_) (hnull m)⟩
    exact ⟨mem_univ _, fun h => hp.2 ⟨hp.1, mem_univ _, h⟩⟩
  have hSS : ∀ m, (P.prod (uniformBox (L m))) (S m) = (P.prod (uniformBox (L m))) (S0 m) :=
    fun m => measure_congr (hae m)
  obtain ⟨φ, hφ, ℓ, hℓ, ht⟩ := key S
    (fun m => (hS0 m).inter (MeasurableSet.univ.prod (Finset.measurableSet _)))
    (fun m p hp => hSE0 m p hp.1) (fun m p hp => hp.2) (fun m => by rw [hSS]; exact hq0 m)
  refine ⟨φ, hφ, ℓ, hℓ, ?_⟩
  refine ht.congr fun m => ?_
  rw [hSS (φ m), setIntegral_congr_set (hae (φ m))]

end AhlbergHoffman.A2.PartD
