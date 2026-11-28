/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsMeasure

/-!
# Weighted Kac inequality for marked record returns

The excursion estimate used for the integrability of the record defect, transferred from
measurable versions and a null-measurable version of the return set.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF.MarkedRecordAux

theorem firstReturn_weighted_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f g : α → α}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hfm : Measure.map f ν = ν) (hgm : Measure.map g ν = ν)
    (hinv : ∀ᵐ x ∂ν, g (f x) = x ∧ f (g x) = x)
    {U : Set α} (hU : NullMeasurableSet U ν) {w : α → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x in U, ∑ j ∈ Finset.range (PartE.returnTime f U x), w (f^[j] x) ∂ν ≤
      ∫⁻ x, w x ∂ν := by
  let f' := hf.mk f
  let g' := hg.mk g
  let V := toMeasurable ν U
  have hV : MeasurableSet V := measurableSet_toMeasurable ν U
  have hUV : U =ᵐ[ν] V := hU.toMeasurable_ae_eq.symm
  have hres : ν.restrict U = ν.restrict V := Measure.restrict_congr_set hUV
  have hf' : MeasurePreserving f' ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hfm⟩
  have hg' : MeasurePreserving g' ν ν :=
    ⟨hg.measurable_mk, (Measure.map_congr hg.ae_eq_mk).symm.trans hgm⟩
  have hi' : ∀ᵐ x ∂ν, g' (f' x) = x ∧ f' (g' x) = x := by
    filter_upwards [hinv, hf.ae_eq_mk, hg.ae_eq_mk,
      hf'.quasiMeasurePreserving.ae hg.ae_eq_mk,
      hg'.quasiMeasurePreserving.ae hf.ae_eq_mk] with x hi hfx hgx hgf hfg
    change f x = f' x at hfx
    change g x = g' x at hgx
    exact ⟨hgf.symm.trans (by rw [← hfx]; exact hi.1),
      hfg.symm.trans (by rw [← hgx]; exact hi.2)⟩

  let e := PartE.aeInvEquiv hf' hg'
  have hpres := PartE.measurePreserving_aeInvEquiv hf' hg' hi'
  have ha := PartE.ae_mem_aeInvSet hf' hg' hi'
  have hr := ae_returnTime_eq_mk hf hfm hUV
  have hi := JumpDivergeAux.ae_iterate_eq_mk hf hfm
  have heq : ∀ᵐ x ∂ν,
      (∑ j ∈ Finset.range (PartE.returnTime f U x), w (f^[j] x)) =
        ∑ j ∈ Finset.range (PartE.firstReturnTime e V x), w (e^[j] x) := by
    filter_upwards [hr, hi, ha] with x hrx hix hax
    have hr' := PartE.returnTime_aeInvEquiv_of_mem hf' hg' hax V
    rw [hrx, hr']
    apply Finset.sum_congr rfl
    intro j hj
    rw [hix j, PartE.iterate_aeInvEquiv_of_mem hf' hg' hax j]
  calc
    _ = ∫⁻ x in V, ∑ j ∈ Finset.range (PartE.firstReturnTime e V x), w (e^[j] x) ∂ν := by
      rw [← hres]
      exact lintegral_congr_ae (ae_restrict_of_ae heq)
    _ ≤ ∫⁻ x, w x ∂ν := PartE.lintegral_sum_range_firstReturnTime_le hpres hV hw

end AhlbergHoffman.A2.PartF.MarkedRecordAux
