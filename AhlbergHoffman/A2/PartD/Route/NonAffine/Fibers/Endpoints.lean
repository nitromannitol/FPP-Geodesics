/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Fibers.Stationary
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Fibers.Canonical
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Fibers.EndpointsAux

/-!
# Identification of the stationary mixture on the endpoint fibers

Disintegrate over a real encoding of both slope coordinates. On almost every
fiber the recovering corollary identifies a canonical family; the closed bracket then forces its
slope to be an endpoint. Integrating the fiberwise assertion proves the disintegration statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartD

/-- **Disintegration over the slope**:
the independent invariant slope lies at an endpoint of the gap, and its arrow
path is the canonical path at that endpoint. -/
theorem ae_slope_eq_endpoints_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (Q : Measure (Config × CocycleSpace)) [IsProbabilityMeasure Q]
    (hst : IsStationaryLaw P Q) (hcal : IsCalibratedGraphLaw Q) (hbrk : ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (arrowPath p.2.2 0))
    (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRinv : ∀ z, ∀ᵐ p ∂Q, R (jointShift z p) = R p)
    (hRasym : ∀ᵐ p ∂Q, Tendsto (fun z : ℤ × ℤ => |p.2.1 0 z - R p (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) = P B' * Q {p | slopeCoords (R p) ∈ T}) :
    ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0) := by
  let e := embeddingReal (ℝ × ℝ)
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal (ℝ × ℝ)
  let Ψ := fun p => e (slopeCoords (R p))
  have hcoords : Measurable fun p => slopeCoords (R p) :=
    (hRm (toPlane (1, 0))).prodMk (hRm (toPlane (0, 1)))
  have hΨ : Measurable Ψ := he.measurable.comp hcoords
  have hΨinv : ∀ z, (fun p => Ψ (jointShift z p)) =ᵐ[Q] Ψ := by
    intro z
    filter_upwards [hRinv z] with p hp using congrArg (fun r => e (slopeCoords r)) hp
  have hind : ∀ (A : Set Config) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      Q (Prod.fst ⁻¹' A ∩ Ψ ⁻¹' B) = P A * Q (Ψ ⁻¹' B) := by
    intro A B hA hB
    exact hRind A (e ⁻¹' B) hA (he.measurable hB)
  obtain ⟨κ, hκ, hdis, hfib⟩ := exists_stationary_fibers (fibers_stationaryExtension hst) hΨ hΨinv hind
  have : IsMarkovKernel κ := hκ
  have hcomp : κ ∘ₘ (Q.map Ψ) = Q := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, ← hdis s hs]
  have hcalfib := Measure.ae_ae_of_ae_comp (hcomp.symm ▸ hcal)
  have hbrfib := Measure.ae_ae_of_ae_comp (hcomp.symm ▸ hbrk)
  have hasymfib := Measure.ae_ae_of_ae_comp (hcomp.symm ▸ hRasym)
  have htarget := fibers_measurable_endpoint_event hGa.1.1 hGb.1.1 R hRm a b
  rw [← hcomp]
  apply Measure.ae_comp_of_ae_ae htarget
  filter_upwards [hfib, hcalfib, hbrfib, hasymfib] with t ht hcf hbf haf
  have : IsProbabilityMeasure (κ t) := ht.1.isProbabilityMeasure
  obtain ⟨p₀, hp₀⟩ := ht.2.exists
  let r := R p₀
  have hr : ∀ᵐ p ∂(κ t), R p = r := by
    filter_upwards [ht.2] with p hp
    apply fibers_slopeCoords_injective
    exact he.injective (hp.trans hp₀.symm)
  have hrasym : ∀ᵐ p ∂(κ t), Tendsto
      (fun z : ℤ × ℤ => |p.2.1 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
    filter_upwards [hr, haf] with p hp ha
    rwa [hp] at ha
  have hfixed := fibers_ae_endpoints_of_deterministic_slope P hP hab hGa hGb (κ t)
    ht.1 hcf hbf r hrasym
  filter_upwards [hr, hfixed] with p hp hf
  rcases hf with ⟨ha, heq⟩ | ⟨hb, heq⟩
  · exact Or.inl ⟨hp.trans ha, heq⟩
  · exact Or.inr ⟨hp.trans hb, heq⟩

end AhlbergHoffman.A2.PartD
