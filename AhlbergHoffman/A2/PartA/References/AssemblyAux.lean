/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.WeakLimitAux
public import AhlbergHoffman.A2.PartA.References.SlopeAux
public import AhlbergHoffman.A2.PartA.References.CalibrationAux
public import AhlbergHoffman.A2.PartA.References.EnvironmentalAux
public import AhlbergHoffman.A2.PartA.References.ModifiedEnvironmentAux
public import AhlbergHoffman.A2.PartA.References.CoalescenceAux

/-!
# Endpoint slopes: assembly from the barrier lemma

The assembly of the endpoint slope proposition from the proved sub-lemmas, stated with the finite barrier event
(`exists_finite_barrier_event`) as an explicit hypothesis `h09`. Given the finite barrier event,
the proposition is `extremePoints_supportSet_subset_slopeSet_of_barrier` applied to it.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "X" => R418.Exist.Xsp
local notation "πX" => R418.Exist.envOf
local notation "τX" => R418.Exist.shiftX
local notation "bX" => R418.Exist.bX
local notation "dX" => (fun (ξ : X) (x : Z2) => R418.Exist.succX ξ x - x)

/-- The endpoint slope proposition (`extremePoints_supportSet_subset_slopeSet`) from the finite barrier event
(hypothesis `h09`). -/
theorem extremePoints_supportSet_subset_slopeSet_of_barrier
    (h09 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P],
      AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ →
      ∀ {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}, R418.IsStationaryExtension P Q τ π →
      ∀ {d : Ω → Z2 → Z2}, (∀ x, Measurable fun w => d w x) →
      (∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) →
      (∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) → ∀ (r : Plane →L[ℝ] ℝ), IsSupporting μ r →
      (∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r) → ∀ (n : Z2), n ∈ eightNormals →
      (∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) →
      ¬ (∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)) →
      ∃ (N : ℤ) (K : Finset Z2) (o v x : Z2) (F : Finset Edge) (lam : ℝ) (E : Set Ω),
      MeasurableSet E ∧ 0 < Q E ∧ 0 < lam ∧
      (∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)}) ∧ normalCoord n x ≤ N ∧
      ∀ w ∈ E,
      (∀ a ∈ ({o, v, x} : Set Z2), avoidsEdges (arrowPath (d w)) F a) ∧
      ∀ (ω' : Config) (d' : Z2 → Z2), IsMetricConfig ω' →
      (∀ a, arrowPath d' a ∈ rays ω' a) →
      (∀ e, π w e ≤ ω' e) → (∀ e, e ∉ F → ω' e = π w e) →
      (∀ e ∈ F, lam ≤ (ω' e : ℝ)) →
      (∀ a ∈ ({o, v, x} : Set Z2), arrowPath d' a = arrowPath (d w) a) →
      ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath d') (arrowPath d' x k),
      normalCoord n z ≤ N → z ∈ K)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) (p : Plane) (hp : μ.1 p = 1) :
    (supportSet μ p).extremePoints ℝ ⊆ slopeSet P := by
  intro r hr
  have hrS : IsSupporting μ r := (extremePoints_subset hr).1
  obtain ⟨ν, φ, hφ, hν⟩ :=
    R418.Exist.exists_tendsto_lawPM (P := P) (R418.Exist.ne_zero_of_isSupporting hrS)
  obtain ⟨hE, hb, hgeo, hcal, hmean⟩ := stationary_hitting_limit_properties P hP μ hμ r hrS hφ hν
  obtain ⟨hlin, hdir⟩ := ae_slope_eq_of_extreme_support hP μ hμ p hp r hr hE hb hgeo hcal
    (fun z => (hmean z).2)
  have hcoal := ae_hitting_limit_coalesces_of_lower_ancestors
    (fun P _ hP μ hμ r hr {ν φ} hφ hν hdir hnc =>
      exists_dominated_measure_with_finite_lower_ancestors_of_barrier h09 P hP μ hμ r hr hφ hν
        hdir hnc)
    P hP μ hμ r hrS hφ hν hdir
  have hd : ∀ x, Measurable fun ξ : X => dX ξ x := fun x =>
    (R418.Exist.measurable_succX x).sub_const x
  have hcov : ∀ᵐ ξ ∂(ν : Measure X), ∀ z x, dX (τX z ξ) x = dX ξ (x + z) := by
    refine Filter.Eventually.of_forall fun ξ z x => ?_
    simp only [R418.Exist.succX_shiftX]
    abel
  have hslope : ∀ᵐ ξ ∂(ν : Measure X), BusemannLinearTo (πX ξ) (arrowPath (dX ξ) 0) r := by
    filter_upwards [hlin, hgeo, hcoal, hcal, hb.ae_additive] with ξ hl hg hc hca hadd
    exact ⟨bX ξ, isBusemann_of_calibrated_coalescing_arrows (πX ξ) (dX ξ) (bX ξ)
      (fun x y w => hadd x y w) hg hc hca 0, hl⟩
  obtain ⟨G, hG, -⟩ := exists_environmental_family_of_stationary_coalescing_arrows hP hE hd hcov
    hgeo hcoal r hslope
  exact ⟨G, hG⟩

end AhlbergHoffman.A2.PartA
