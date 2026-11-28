/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TubeGeometry
public import AhlbergHoffman.Strict.Roads.RestrictedPeriodMean
public import AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
import Mathlib.MeasureTheory.Integral.Prod
public import AhlbergHoffman.R418.Basic.Plane

/-! # An admissible road from the confined patch minima

Every field is proved for the occurrence, record and complete input
spaces. The rule can use any private field and ignores its samples.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

def restrictedAdmissibleRoad {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (n m : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (ρ r : ℝ)
    {z : ℤ × ℤ} (hz : z ≠ 0) (hzPlane : toPlane z = ((n : ℝ) / m) • d)
    [Nonempty (RestrictedPath (obliqueBall frame 0 (ρ * n)) 0 z)]
    (hi : Integrable (fun ω => (restrictedCost (obliqueBall frame 0 (ρ * n)) 0 z ω : ℝ)) P)
    (htrack : ρ + ‖frame d‖ / m ≤ r) (hr10 : r ≤ 10) (U : PrivateField) :
    AdmissibleRoad P n frame d r U := by
  let V := obliqueBall frame 0 (ρ * n)
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ) ≠ 0 := by positivity
  refine {
    period_lattice := ⟨(m : ℕ) • z, ?_⟩
    rule := fun q => restrictedPatchWalk V z hz m q.1
    measurable_rule := ?_
    tracking := ?_
    locality := ?_
    covariance := ?_
    finite_period_mean := ?_ }
  · rw [Shape.toPlane_nsmul, hzPlane, smul_smul]
    congr 1
    change (m : ℝ) * ((n : ℝ) / m) = n
    field_simp
  · let := U.sampleMeasurable
    exact (measurable_restrictedPatchWalk V z hz m).comp measurable_fst
  · let := U.sampleMeasurable
    apply Filter.Eventually.of_forall
    intro q u
    apply (scaledConcatenatedWalk_tracking hz (restrictedPatches V z q.1) n m frame d hzPlane
      (fun k x hx => ?_) u).trans htrack
    have hxV := restrictedPatches_mem V z q.1 k hx
    simpa only [V, mem_obliqueBall, R418.toPlane_zero', sub_zero] using hxV
  · intro a b hab
    let := U.sampleMeasurable
    let E := nominalTubeEdges n frame d a b
    let J : Set U.Index := {i | (1 / (n : ℝ)) • U.location i ∈ nominalTube frame d a b}
    let coords (q : Config × (U.Index → U.Sample)) :=
      ((fun e : E => q.1 e.val), fun i : J => q.2 i.val)
    let : MeasurableSpace (Config × (U.Index → U.Sample)) := MeasurableSpace.comap coords inferInstance
    have hcoords : Measurable coords := comap_measurable _
    have hf : Measurable[inferInstance, cylinderEvents E]
        (fun q : Config × (U.Index → U.Sample) => q.1) := by
      apply measurable_cylinderEvents_iff.2
      intro e he
      exact (measurable_pi_apply (⟨e, he⟩ : E)).comp (measurable_fst.comp hcoords)
    have hrecord := measurable_restrictedPatchRecord_cylinder V z hz m E hab
      (fun k hk => shifted_regionEdges_subset_tube n m frame d hzPlane hab
        (htrack.trans hr10) hk)
    exact hrecord.comp hf
  · let := U.sampleMeasurable
    apply Filter.Eventually.of_forall
    intro q i w hw
    have hw' : w = (i * (m : ℤ)) • z := by
      apply MetricGraph.toPlane_injective
      rw [hw, R418.toPlane_zsmul, hzPlane, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    rw [hw']
    obtain ⟨K, hv, hc⟩ := restrictedPatchWalk_reindex V z hz m q.1 (i * (m : ℤ))
    refine ⟨K, hv, fun u => ?_⟩
    have hh := hc u
    have hdiv : ((i * (m : ℤ) : ℤ) : ℝ) / m = i := by push_cast; field_simp
    simpa only [hdiv] using hh
  · let := U.sampleMeasurable
    have (j : U.Index) := U.probability j
    intro i
    exact measurePreserving_fst.integrable_comp_of_integrable
      (integrable_restrictedPatch_period V z hPF hi hz m i)

end AhlbergHoffman.Strict.Roads
