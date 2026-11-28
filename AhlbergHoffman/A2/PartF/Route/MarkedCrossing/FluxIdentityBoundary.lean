/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityCell
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Boundary increments of the marked cell flux

Helpers for the marked flux identity. Apply the profile integral identity to
the bottom and top edges and sum the resulting cocycle differences over the marked slopes.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- The profile differences are Borel in the time coordinate even for arbitrary environmental data. -/
theorem integrableOn_profile_sub_of_lintegral_lt_top (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (x y : Vertex)
    (hfin : (∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal |Profile B ω t y - Profile B ω t x|) < ⊤) :
    IntegrableOn (fun t => Profile B ω t y - Profile B ω t x) (Ioo 0 (L ω)) := by
  have hm : Measurable (fun t => Profile B ω t y - Profile B ω t x) :=
    (measurable_deriv (fun t => B ω t 0 y)).sub (measurable_deriv (fun t => B ω t 0 x))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hfin

/-- The signed cell flux is the sum of the horizontal boundary cocycle differences. -/
theorem integral_cellVerticalDifference_eq_boundary (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (Bp Bm : Cocycle) (hL : 0 ≤ L ω)
    (hfin : ∀ x y : Vertex,
      (∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal |Profile B ω t y - Profile B ω t x|) < ⊤)
    (hId : ∀ x y : Vertex, (∫ t in (0 : ℝ)..L ω, Profile B ω t y - Profile B ω t x) =
      Bm x y - Bp x y)
    (hi : Integrable cellVerticalDifference (currentMeasure (Measure.dirac ω) L B)) :
    (∫ ξ, cellVerticalDifference ξ ∂currentMeasure (Measure.dirac ω) L B) =
      (Bm (corner 0 0) (corner 0 1) - Bp (corner 0 0) (corner 0 1)) +
        (Bm (corner 0 3) (corner 0 2) - Bp (corner 0 3) (corner 0 2)) := by
  have hEq (x y : Vertex) :
      (∫ t in Ioo 0 (L ω), Profile B ω t y - Profile B ω t x) = Bm x y - Bp x y := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL]
    exact hId x y
  have h₁ := integrableOn_profile_sub_of_lintegral_lt_top L B ω (corner 0 0) (corner 0 1)
    (hfin _ _)
  have h₂ := integrableOn_profile_sub_of_lintegral_lt_top L B ω (corner 0 3) (corner 0 2)
    (hfin _ _)
  calc
    (∫ ξ, cellVerticalDifference ξ ∂currentMeasure (Measure.dirac ω) L B) =
        ∫ t in Ioo 0 (L ω),
          (Profile B ω t (corner 0 1) - Profile B ω t (corner 0 0)) +
            (Profile B ω t (corner 0 2) - Profile B ω t (corner 0 3)) := by
      rw [integral_cellVerticalDifference L B ω hi]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by ring
    _ = _ := by rw [integral_add h₁ h₂, hEq, hEq]

/-- The total profile estimate supplies a finite integral for each individual slope. -/
theorem profile_sub_lintegral_lt_top_of_marked_bound {P : Measure Config} {μ : PlaneNorm}
    {J : Chart} {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {ω : Config}
    (hbound : ∀ x y : Vertex, ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
      ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal
        |Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x| ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ)))
    (ρ : jumpSetIntPlus P μ J O Ms Xb ω) (x y : Vertex) :
    (∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal
      |Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x|) < ⊤ :=
  lt_of_le_of_lt ((ENNReal.le_tsum ρ).trans (hbound x y)) ENNReal.ofReal_lt_top

/-- Sum the fixed-environment cell flux over the marked slopes. -/
theorem integral_markedKernel_cellVerticalDifference {P : Measure Config} {μ : PlaneNorm}
    {J : Chart} {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {ω : Config}
    (hL : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω, 0 ≤ D.L ω ρ)
    (hbound : ∀ x y : Vertex, ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
      ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal
        |Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x| ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ)))
    (hId : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω, ∀ x y : Vertex,
      (∫ t in (0 : ℝ)..D.L ω ρ, Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x) =
        O.Bm ρ ω x y - O.Bp ρ ω x y)
    (hi : Integrable (fun ξ : MarkedState D => cellVerticalDifference ξ.state)
      (markedKernel P μ J O Ms Xb D ω)) :
    (∫ ξ, cellVerticalDifference ξ.state ∂markedKernel P μ J O Ms Xb D ω) =
      ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ((O.Bm ρ ω (corner 0 0) (corner 0 1) - O.Bp ρ ω (corner 0 0) (corner 0 1)) +
          (O.Bm ρ ω (corner 0 3) (corner 0 2) - O.Bp ρ ω (corner 0 3) (corner 0 2))) := by
  unfold markedKernel at hi ⊢
  rw [integral_sum_measure hi]
  apply tsum_congr
  intro ρ
  have hiρ := hi.mono_measure (Measure.le_sum _ ρ)
  rw [integral_map (measurable_marked_mk D ρ).aemeasurable hiρ.aestronglyMeasurable]
  apply integral_cellVerticalDifference_eq_boundary (D.lAt ρ) (D.bAt ρ) ω (O.Bp ρ ω) (O.Bm ρ ω)
    (hL ρ ρ.2) (profile_sub_lintegral_lt_top_of_marked_bound hbound ρ) (hId ρ ρ.2)
  exact (integrable_map_measure hiρ.aestronglyMeasurable (measurable_marked_mk D ρ).aemeasurable).mp hiρ

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
