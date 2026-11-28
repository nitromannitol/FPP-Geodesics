/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.EndsOrder
public import AhlbergHoffman.A2.PartE.Route.ClassCoalesce

/-!
# `P_+`-almost every state is good

Cell form of the crossing-system proposition.

`goodSet` bundles `Σ_cross^+`, `ω ∈ Ω_**`, the two-sided velocity `c u_J` of the crossing sequence, the
coalescence of all left rays and of all right rays, and the five conditions of the end order.

* `ae_mem_goodSet_route_of_coalesce`: the coalescence clauses are an explicit hypothesis; the
  other clauses are the velocity (the velocity of a state of `Σ_cross^+` is a positive multiple
  of `u_J`, the ends of a crossed edge are within bounded distance) and the end order (`ae_endsOrder_route`).
* `ae_mem_goodSet_route`: `ae_coalesce_sideRays_route` supplies the hypothesis.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The velocity of the crossing sequence, as the four limits of `goodSet` (the lower endpoints of the
crossed edges are within bounded distance of the upper ones). -/
theorem goodSet_velocity {D : VarData} {ξ : CrossState D} {u : Plane} {c : ℝ}
    (hv : HasCrossVelocity D ξ (c • u)) :
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop
        (𝓝 (-(c • u))) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ (-(n : ℤ)))) atTop
        (𝓝 (-(c • u))) :=
  ⟨hv.1, hv.2,
    endsOrder_velocity_congr (x := fun n : ℕ => xMinus D ξ n) (C := 4)
      (fun n => endsOrder_norm_xPlus_sub D ξ n) hv.1,
    endsOrder_velocity_congr (x := fun n : ℕ => xMinus D ξ (-(n : ℤ))) (C := 4)
      (fun _ => endsOrder_norm_xPlus_sub D ξ _) hv.2⟩

/-- `P_+`-almost surely `χ ∈ Σ_good^+`, with the coalescence of all left rays and of all right rays as a hypothesis. -/
theorem ae_mem_goodSet_route_of_coalesce (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u)
    (hcoal : ∀ᵐ ξ ∂(plusMeasure P D Ω u),
      (∀ m n : ℤ, Coalesce (leftRay D G ξ m) (leftRay D G ξ n)) ∧
        ∀ m n : ℤ, Coalesce (rightRay D G ξ m) (rightRay D G ξ n)) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u := by
  filter_upwards [endsOrder_ae_base P hP hab hGa hGb hD hΩ hμ hu,
    endsOrder_ae_gm P hP hab hGm hGa hGb hD hμ hu, hcoal] with ξ hξ hgm hco
  obtain ⟨hξp, ⟨c, hc, hv⟩, hdir⟩ := hξ
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    endsOrder_clauses hΩ hξp.1 (endsOrder_gapDirection_norm hu) hc hv hdir hgm.1 hgm.2
  obtain ⟨v1, v2, v3, v4⟩ := goodSet_velocity hv
  exact ⟨hξp, hξp.1.2.1, ⟨c, hc, v1, v2, v3, v4⟩, hco.1, hco.2, h1, h2, h3, h4, h5⟩

/-- `P_+`-almost surely `χ ∈ Σ_good^+`. -/
theorem ae_mem_goodSet_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u :=
  ae_mem_goodSet_route_of_coalesce P hP hab hGm hGa hGb hD hΩ hμ hu
    (ae_coalesce_sideRays_route P hP hab hGa hGb hD hG hΩ hμ hu)

end AhlbergHoffman.A2.PartE
