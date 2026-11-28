/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityBoundary
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentity
import Mathlib.MeasureTheory.Function.L2Space
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stationarity of the summed horizontal flux

Helper for the marked flux identity. Translation invariance of the environment
law and covariance of the subfamily and cocycles identify the expected top and bottom increments.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- A stationary subfamily has the same expected cocycle increment on a translated edge. -/
theorem integral_sum_translated_horizontal (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Config → Set Slope)
    (hs : ∀ z ω, S (latticeShift z ω) = S ω)
    (Bp Bm : Slope → Config → Cocycle) (z : Vertex)
    (hc : ∀ᵐ ω ∂P, ∀ ρ ∈ S ω,
      Bp ρ (latticeShift z ω) 0 (1, 0) = Bp ρ ω z ((1, 0) + z) ∧
      Bm ρ (latticeShift z ω) 0 (1, 0) = Bm ρ ω z ((1, 0) + z))
    (hi : Integrable (fun ω => ∑' ρ : S ω, (Bp ρ ω 0 (1, 0) - Bm ρ ω 0 (1, 0))) P)
    (hsum : ∀ᵐ ω ∂P, Summable (fun ρ : S ω => Bp ρ ω 0 (1, 0) - Bm ρ ω 0 (1, 0))) :
    Integrable (fun ω => ∑' ρ : S ω, (Bp ρ ω z ((1, 0) + z) - Bm ρ ω z ((1, 0) + z))) P ∧
      (∀ᵐ ω ∂P, Summable (fun ρ : S ω => Bp ρ ω z ((1, 0) + z) - Bm ρ ω z ((1, 0) + z))) ∧
      (∫ ω, ∑' ρ : S ω, (Bp ρ ω z ((1, 0) + z) - Bm ρ ω z ((1, 0) + z)) ∂P) =
        ∫ ω, ∑' ρ : S ω, (Bp ρ ω 0 (1, 0) - Bm ρ ω 0 (1, 0)) ∂P := by
  let F := fun ω => ∑' ρ : S ω, (Bp ρ ω 0 (1, 0) - Bm ρ ω 0 (1, 0))
  have he : (fun ω => ∑' ρ : S ω, (Bp ρ ω z ((1, 0) + z) - Bm ρ ω z ((1, 0) + z))) =ᵐ[P]
      (fun ω => F (latticeShift z ω)) := by
    filter_upwards [hc] with ω hω
    dsimp only [F]
    rw [hs z ω]
    apply tsum_congr
    intro ρ
    rw [(hω ρ ρ.2).1, (hω ρ ρ.2).2]
  refine ⟨((hP.ergodic.1 z).integrable_comp_of_integrable hi).congr he.symm, ?_, ?_⟩
  · have hsum' := (hP.ergodic.1 z).quasiMeasurePreserving.ae hsum
    filter_upwards [hc, hsum'] with ω hω hωsum
    rw [hs z ω] at hωsum
    convert hωsum using 1
    funext ρ
    rw [(hω ρ ρ.2).1, (hω ρ ρ.2).2]
  · rw [integral_congr_ae he]
    have hmi : AEStronglyMeasurable F (P.map (latticeShift z)) := by
      rw [(hP.ergodic.1 z).map_eq]
      exact hi.aestronglyMeasurable
    have hh := integral_map (hP.ergodic.1 z).aemeasurable hmi
    rw [(hP.ergodic.1 z).map_eq] at hh
    exact hh.symm

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
