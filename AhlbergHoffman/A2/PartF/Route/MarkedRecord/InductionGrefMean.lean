/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityMeasure
public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Core

/-!
# Vanishing nonnegative defect at integrable record times

The Birkhoff argument for the zero record defect, with an a.e.
measurable return map and a measurable representative.
-/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.MarkedRecordAux

/-- A sublinear sum at integrable positive return times has zero conditional mean. -/
theorem record_condExp_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {S T : α → α} (hT : MeasurePreserving T ν ν)
    (he : T =ᵐ[ν] S) {r : α → ℕ} {f : α → ℝ}
    (hr : Integrable (fun x => (r x : ℝ)) ν) (hf : Integrable f ν)
    (hrpos : ∀ᵐ x ∂ν, 1 ≤ r x) (hnn : 0 ≤ᵐ[ν] f)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun q : ℕ =>
      ((∑ i ∈ Finset.range q, (r (S^[i] x) : ℝ))⁻¹) *
        (∑ i ∈ Finset.range q, f (S^[i] x))) atTop (𝓝 0)) :
    ν[f | MeasurableSpace.invariants T] =ᵐ[ν] 0 ∧ f =ᵐ[ν] 0 := by
  have hi := OneCornerCrossingAux.ae_iterates_eq hT.quasiMeasurePreserving he
  have hrall : ∀ᵐ x ∂ν, ∀ i : ℕ, 1 ≤ r (T^[i] x) :=
    ae_all_iff.mpr fun i => (hT.iterate i).quasiMeasurePreserving.ae hrpos
  have hBr := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT hr
  have hz : ν[f | MeasurableSpace.invariants T] =ᵐ[ν] 0 := by
    apply PartE.condExp_invariants_ae_eq_zero_of_tendsto hT hf
    filter_upwards [hi, hrall, hBr, hlim] with x hi hpos hBr hlim
    have hlim' : Tendsto (fun q : ℕ =>
        ((∑ i ∈ Finset.range q, (r (T^[i] x) : ℝ))⁻¹) *
          (∑ i ∈ Finset.range q, f (T^[i] x))) atTop (𝓝 0) := by
      simpa only [hi] using hlim
    have hprod := hBr.mul hlim'
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hsum : 0 < ∑ i ∈ Finset.range q, (r (T^[i] x) : ℝ) := by
      have hle : (q : ℝ) ≤ ∑ i ∈ Finset.range q, (r (T^[i] x) : ℝ) := by
        calc
          (q : ℝ) = ∑ _i ∈ Finset.range q, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => by exact_mod_cast hpos i
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      exact hqpos.trans_le hle
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    field_simp
  refine ⟨hz, ?_⟩
  have hint := integral_condExp (μ := ν) (f := f) (MeasurableSpace.invariants_le T)
  have hzero : ∫ x, f x ∂ν = 0 := by
    rw [← hint]
    exact integral_eq_zero_of_ae hz
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hf).mp hzero

/-- The induced iterates are the original iterates at the sum of return times. -/
theorem iterate_inducedMap_eq_sum {α : Type*} (S : α → α) (U : Set α) (x : α) (q : ℕ) :
    (PartE.inducedMap S U)^[q] x =
      S^[∑ i ∈ Finset.range q, PartE.returnTime S U ((PartE.inducedMap S U)^[i] x)] x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', PartE.inducedMap, ih,
      add_comm, Function.iterate_add_apply]

end AhlbergHoffman.A2.PartF.MarkedRecordAux
