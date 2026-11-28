/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Rescaling.Records
public import AhlbergHoffman.Strict.R415.P10.Rescaling.Inputs
public import AhlbergHoffman.Strict.R415.P10.Rescaling.Costs
import Mathlib.Tactic

/-! # From a physical road with structural input radius to the admissible class

`RoadWithInputRadius` retains the
fields of the admissible road class with its input radius exposed. The output road
must supply these fields; this file proves that period grouping validates every
field. Private inputs retain the actual lattice shift and physical locations.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P10

/-- The physical output before grouping D old periods. Its locality is the
literal weight/private observation sigma-algebra in the radius-L tube. -/
structure RoadWithInputRadius (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ+)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (r L : ℝ) (U : PrivateField) where
  period_lattice : ∃ z : ℤ × ℤ, toPlane z = (n : ℝ) • d
  rule : Config × (U.Index → U.Sample) → ParametrizedWalk
  measurable_rule : letI := U.sampleMeasurable; Measurable (fun q => (rule q).1)
  tracking : letI := U.sampleMeasurable
    ∀ᵐ q ∂P.prod (Measure.infinitePi U.law), ∀ u : ℝ,
      ‖frame ((1/(n : ℝ)) • walkPoint (rule q) u-(rule q).1.2 u • d)‖ ≤ r
  locality : ∀ a b : ℝ, ∀ hab : a ≤ b,
    Measurable[roadInputSigma U n frame d L a b,borel _] (fun q => roadRecord (rule q) a b hab)
  covariance : letI := U.sampleMeasurable
    ∀ᵐ q ∂P.prod (Measure.infinitePi U.law), ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (n : ℝ) • ((i : ℝ) • d) →
      let shifted := rule (q.1 ∘ Bridge.edgeShift z,q.2 ∘ U.shift z)
      ∃ k : ℤ, (∀ j : ℤ, (rule q).1.1 (j+k) = shifted.1.1 j+z) ∧
        ∀ t : ℝ, (rule q).1.2 (t+k) = shifted.1.2 t+i
  finite_period_mean : ∀ i : ℤ, letI := U.sampleMeasurable
    Integrable (fun q => roadPeriodCost q.1 (rule q) i) (P.prod (Measure.infinitePi U.law))

/-- Tracking scales by D in the original norm, without a change of physical walk. -/
theorem scaleClock_tracking (D n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane)
    (R : ParametrizedWalk) (u r : ℝ)
    (htrack : ‖frame ((1/(n : ℝ)) • walkPoint R u-R.1.2 u • d)‖ ≤ (D : ℝ)*r) :
    ‖frame ((1/((D*n : ℕ+) : ℝ)) • walkPoint (Roads.scaleClock R D) u-
      (Roads.scaleClock R D).1.2 u • d)‖ ≤ r := by
  have he : (1/((D*n : ℕ+) : ℝ)) • walkPoint (Roads.scaleClock R D) u-
      (Roads.scaleClock R D).1.2 u • d =
        (1/(D : ℝ)) • ((1/(n : ℝ)) • walkPoint R u-R.1.2 u • d) := by
    change (1/((D*n : ℕ+) : ℝ)) • walkPoint R u-(R.1.2 u/(D : ℝ)) • d = _
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> push_cast <;> field_simp
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(D : ℝ))]
  apply (mul_le_mul_of_nonneg_left htrack (by positivity)).trans_eq
  field_simp

/-- Grouping D periods keeps the same first-occurrence normalization and
multiplies the nominal lattice period. It does not alter U.shift or U.location. -/
def RoadWithInputRadius.rescale {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r L : ℝ} {U : PrivateField}
    (R : RoadWithInputRadius P n frame d r L U) (D : ℕ+) (rOut : ℝ)
    (htrack : r ≤ (D : ℝ)*rOut) (hL : L ≤ 10*(D : ℝ)) : AdmissibleRoad P (D*n) frame d rOut U where
  period_lattice := by
    obtain ⟨z,hz⟩ := R.period_lattice
    refine ⟨(D : ℕ) • z,?_⟩
    rw [Shape.toPlane_nsmul,hz,smul_smul]
    congr 1
    push_cast
    rfl
  rule q := Roads.scaleClock (R.rule q) D
  measurable_rule := by
    let := U.sampleMeasurable
    exact Roads.measurable_scaleClock R.measurable_rule D
  tracking := by
    let := U.sampleMeasurable
    filter_upwards [R.tracking] with q hq
    intro u
    exact scaleClock_tracking D n frame d (R.rule q) u rOut ((hq u).trans htrack)
  locality := by
    intro a b hab
    let := U.sampleMeasurable
    have hBorel : (borel RoadRecord) = (inferInstance : MeasurableSpace RoadRecord) :=
      (@BorelSpace.measurable_eq RoadRecord _ _ inferInstance).symm
    have hold := R.locality (a*(D : ℝ)) (b*(D : ℝ)) (mul_le_mul_of_nonneg_right hab (by positivity))
    have hold' : Measurable[roadInputSigma U n frame d L (a*(D : ℝ)) (b*(D : ℝ))]
        (fun q => roadRecord (R.rule q) (a*(D : ℝ)) (b*(D : ℝ))
          (mul_le_mul_of_nonneg_right hab (by positivity))) := by
      rwa [hBorel] at hold
    have hm := (measurable_rescaleRecord D).comp hold'
    have heq : (fun q => roadRecord (Roads.scaleClock (R.rule q) D) a b hab) =
        rescaleRecord D ∘ (fun q => roadRecord (R.rule q) (a*(D : ℝ)) (b*(D : ℝ))
          (mul_le_mul_of_nonneg_right hab (by positivity))) :=
      funext (fun q => roadRecord_scaleClock (R.rule q) D a b hab)
    rw [heq]
    rw [hBorel]
    exact hm.mono (roadInputSigma_rescale U D n frame d L a b hL) le_rfl
  covariance := by
    let := U.sampleMeasurable
    filter_upwards [R.covariance] with q hq
    intro i z hz
    have hz' : toPlane z = (n : ℝ) • (((i*(D : ℤ) : ℤ) : ℝ) • d) := by
      rw [hz,smul_smul,smul_smul]
      congr 1
      push_cast
      ring
    obtain ⟨k,hv,hc⟩ := hq (i*(D : ℤ)) z hz'
    refine ⟨k,hv,fun t => ?_⟩
    change (R.rule q).1.2 (t+k)/(D : ℝ) =
      (R.rule (q.1 ∘ Bridge.edgeShift z,q.2 ∘ U.shift z)).1.2 t/(D : ℝ)+(i : ℝ)
    rw [hc,Int.cast_mul,Int.cast_natCast,add_div,mul_div_cancel_right₀ _ (by positivity : (D : ℝ) ≠ 0)]
  finite_period_mean i := by
    let := U.sampleMeasurable
    exact integrable_grouped_period _ Prod.fst R.rule D i R.finite_period_mean

end AhlbergHoffman.Strict.R415.P10
