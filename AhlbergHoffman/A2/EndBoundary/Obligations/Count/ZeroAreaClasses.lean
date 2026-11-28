/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaClassesAuxSum
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassSumLaw
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroOfPerimeterProduct

/-!
# Zero area for every group of ends with a common asymptote
Part IV, Sections 4 and 5.2; Part II, Section 5.2 (multiple-group test of subsec:perimeter and subsec:class-tests; the groups at smooth singleton contacts together, here all groups of ends with a common asymptote).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Zero area for every group of ends with a common asymptote** (Part IV, Sections 4 and 5.2).
Under A2, let `(H, B)` be a measurably enumerated covariant collection of represented ends. Almost surely, for every
member `i` and every unit face, the face supremum `H_F` of the sub-collection of members whose Busemann functions are
asymptotically linear to a common form with that of `i` vanishes. -/
theorem ae_faceSup_slopeClass_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) :
    ∀ᵐ ω ∂P, ∀ (i : ℕ) (c : ℤ × ℤ),
      faceSup ω (fun j : {j : ℕ // ∃ r : Plane →L[ℝ] ℝ,
        BusemannLinearTo ω (H i ω 0) r ∧ BusemannLinearTo ω (H j ω 0) r} => H j.1 ω)
        (fun j => B j.1 ω) (unitFace c) = 0 := by
  classical
  obtain ⟨S, hSm, hScov, hSeq⟩ := exists_measurable_covariant_slopeClass_sum P hP H B hHB
  let X : ℕ → Config → ENNReal := fun N ω =>
    8 * (zeroClassesRange B N ω / N + 2 * (zeroClassesMax N ω / N))
  let Y : ℕ → Config → ENNReal := fun N ω => zeroClassesTotal N ω / N
  have hXm : ∀ N, AEMeasurable (X N) P := by
    intro N
    exact (((zeroClassesRange_measurable B hHB.2.1 N).div_const _).fun_add
      (((zeroClassesMax_measurable N).div_const _).const_mul 2)).const_mul 8 |>.aemeasurable
  have hYm : ∀ N, AEMeasurable (Y N) P := fun N =>
    ((zeroClassesTotal_measurable N).div_const _).aemeasurable
  have hbound : ∀ᵐ ω ∂P, ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, S ω ((j : ℤ), (k : ℤ)) ≤
        (N : ENNReal) ^ 2 * (X N ω * Y N ω) := by
    filter_upwards [hSeq, ae_isMetricConfig P hP, hHB.2.2.1,
      Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ] with ω hS hmetric hends hlinear
    have hl : ∀ i, ∃ r ∈ extremeSlopes μ, BusemannLinearTo ω (H i ω 0) r := by
      intro i
      obtain ⟨r, hr, hlin, _⟩ := hlinear 0 _ ((hends i).1.mem_rays 0)
      exact ⟨r, hr, hlin⟩
    intro N
    by_cases hN : N = 0
    · subst N
      simp
    calc (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, S ω ((j : ℤ), (k : ℤ))) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, zeroClassesSum H B ω ((j : ℤ), (k : ℤ)) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          exact hS _
      _ ≤ 8 * (zeroClassesRange B N ω + 2 * zeroClassesMax N ω) * zeroClassesTotal N ω :=
        zeroClasses_sum_bound μ ω hmetric H B (fun i => (hends i).1) (fun i => (hends i).2) hl N
      _ = (N : ENNReal) ^ 2 * (X N ω * Y N ω) := (zeroClasses_scale N hN _ _ _).symm
  have hX : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => X N ω) atTop (𝓝 0) := by
    filter_upwards [zeroClassesRange_small P hP μ hμ H B hHB,
      zeroClassesMax_small P hP] with ω hR hM
    have hr := zeroClasses_div_tendsto (fun N => zeroClassesRange B N ω) hR
    have hm := zeroClasses_div_tendsto (fun N => zeroClassesMax N ω) hM
    have hm2 := ENNReal.Tendsto.const_mul (a := 2) hm (Or.inr (by norm_num))
    have hx := ENNReal.Tendsto.const_mul (a := 8) (hr.add hm2) (Or.inr (by norm_num))
    simpa only [mul_zero, add_zero] using hx
  have hzero := ae_eq_zero_of_perimeter_product P hP S hSm hScov X Y hXm hYm hbound hX
    (zeroClassesTotal_integral P hP)
  have hall : ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ, S ω c = 0 := ae_all_iff.mpr hzero
  filter_upwards [hall, hSeq, hHB.2.2.1,
    Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ] with ω hzero hS hends hlinear
  have hl : ∀ i, ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r := by
    intro i
    obtain ⟨r, _, hr, _⟩ := hlinear 0 _ ((hends i).1.mem_rays 0)
    exact ⟨r, hr⟩
  intro i c
  apply le_antisymm _ zero_le
  calc zeroClassesFace H B ω i c ≤ zeroClassesSum H B ω c :=
      zeroClassesFace_le_sum (fun i => (hends i).2) hl i c
    _ = S ω c := (hS c).symm
    _ = 0 := hzero c

end AhlbergHoffman.A2.EndBoundary
