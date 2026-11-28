/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2FirstReturn

/-!
# First returns for a.e. measurable maps and null-measurable sets

The measure-theoretic part of the marked record returns. Transfer the `PartE`
first-return theorem from measurable versions, including inverse identities
and the Kac bound.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF.MarkedRecordAux

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → α}

theorem ae_returnTime_eq_mk (hf : AEMeasurable f ν) (hmap : Measure.map f ν = ν)
    {U V : Set α} (hUV : U =ᵐ[ν] V) :
    PartE.returnTime f U =ᵐ[ν] PartE.returnTime (hf.mk f) V := by
  have hmk : MeasurePreserving (hf.mk f) ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hmap⟩
  have hmem : ∀ᵐ x ∂ν, ∀ n : ℕ, (hf.mk f)^[n] x ∈ U ↔ (hf.mk f)^[n] x ∈ V := by
    apply ae_all_iff.2
    intro n
    exact (hmk.iterate n).quasiMeasurePreserving.ae (hUV.mono fun _ h => Iff.of_eq h)
  filter_upwards [JumpDivergeAux.ae_iterate_eq_mk hf hmap, hmem] with x hx hm
  unfold PartE.returnTime
  congr 1
  ext n
  simp only [mem_ofPred_eq, hx n, hm n]

theorem firstReturn_ae_spec [IsFiniteMeasure ν]
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hfm : Measure.map f ν = ν) (hgm : Measure.map g ν = ν)
    (hinv : ∀ᵐ x ∂ν, g (f x) = x ∧ f (g x) = x)
    {U : Set α} (hU : NullMeasurableSet U ν) :
    AEMeasurable (PartE.returnTime f U) ν ∧
    (AEMeasurable (PartE.inducedMap f U) (ν[|U]) ∧
      Measure.map (PartE.inducedMap f U) (ν[|U]) = ν[|U]) ∧
    (∀ᵐ x ∂ν, x ∈ U →
      (1 ≤ PartE.returnTime f U x ∧ PartE.inducedMap f U x ∈ U ∧
        ∀ j : ℕ, 1 ≤ j → j < PartE.returnTime f U x → f^[j] x ∉ U) ∧
      PartE.inducedBack g U (PartE.inducedMap f U x) = x ∧
      PartE.inducedMap f U (PartE.inducedBack g U x) = x) ∧
    (∫⁻ x in U, (PartE.returnTime f U x : ℝ≥0∞) ∂ν ≤ ν univ) ∧
    Integrable (fun x => (PartE.returnTime f U x : ℝ)) (ν[|U]) := by
  let f' := hf.mk f
  let g' := hg.mk g
  let V := toMeasurable ν U
  have hV : MeasurableSet V := measurableSet_toMeasurable ν U
  have hUV : U =ᵐ[ν] V := hU.toMeasurable_ae_eq.symm
  have hres : ν.restrict U = ν.restrict V := Measure.restrict_congr_set hUV
  have hcond : ν[|U] = ν[|V] := by
    unfold ProbabilityTheory.cond
    rw [hres, measure_congr hUV]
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
  obtain ⟨hrm, _, _, hmp, hbmp, hspec, hkac, hint⟩ :=
    PartE.inducedMap_spec_of_aeInv hf' hg' hi' hV
  have hr := ae_returnTime_eq_mk hf hfm hUV
  have he := JumpDivergeAux.ae_inducedMap_eq_mk hf hfm hUV
  have hb : PartE.inducedBack g U =ᵐ[ν] PartE.inducedBack g' V :=
    JumpDivergeAux.ae_inducedMap_eq_mk hg hgm hUV
  have heU := ae_restrict_of_ae (s := U) he
  have hbU := ae_restrict_of_ae (s := U) hb
  have hmpU := JumpDivergeAux.measurePreserving_restrict_of_cond hmp
  have hbmpU := JumpDivergeAux.measurePreserving_restrict_of_cond hbmp
  rw [← hres] at hmpU hbmpU
  have hspecU : ∀ᵐ x ∂(ν.restrict U),
      (1 ≤ PartE.returnTime f U x ∧ PartE.inducedMap f U x ∈ U ∧
        ∀ j : ℕ, 1 ≤ j → j < PartE.returnTime f U x → f^[j] x ∉ U) ∧
      PartE.inducedBack g U (PartE.inducedMap f U x) = x ∧
      PartE.inducedMap f U (PartE.inducedBack g U x) = x := by
    have hmem := hmpU.quasiMeasurePreserving.ae (ae_restrict_mem₀ hU)
    filter_upwards [ae_restrict_of_ae hspec, ae_restrict_mem₀ hU,
      ae_restrict_of_ae hUV, ae_restrict_of_ae hr, heU, hbU, hmem,
      hmpU.quasiMeasurePreserving.ae hbU, hbmpU.quasiMeasurePreserving.ae heU,
      ae_restrict_of_ae (JumpDivergeAux.ae_iterate_eq_mk hf hfm),
      ae_restrict_of_ae (show ∀ᵐ x ∂ν, ∀ n : ℕ, f'^[n] x ∈ U ↔ f'^[n] x ∈ V from
        ae_all_iff.2 fun n => (hf'.iterate n).quasiMeasurePreserving.ae
          (hUV.mono fun _ h => Iff.of_eq h))]
      with x hs hx hUVx hrx hex hbx hmemx hbfx hegx hit hsets
    have hsx := hs (hUVx ▸ hx)
    refine ⟨⟨hrx ▸ hsx.1.1, hex ▸ hmemx, ?_⟩, ?_, ?_⟩
    · intro j hj hjr hjU
      exact hsx.1.2.2 j hj (hrx ▸ hjr) ((hsets j).1 (hit j ▸ hjU))
    · rw [hex, hbfx]
      exact hsx.2.1
    · rw [hbx, hegx]
      exact hsx.2.2
  refine ⟨hrm.aemeasurable.congr hr.symm, ?_, (ae_restrict_iff'₀ hU).1 hspecU, ?_, ?_⟩
  · have hecond : PartE.inducedMap f U =ᵐ[ν[|U]] PartE.inducedMap f' V :=
      cond_absolutelyContinuous.ae_le he
    rw [← hcond] at hmp
    exact ⟨hmp.aemeasurable.congr hecond.symm, (Measure.map_congr hecond).trans hmp.map_eq⟩
  · calc
      ∫⁻ x in U, (PartE.returnTime f U x : ℝ≥0∞) ∂ν =
          ∫⁻ x in V, (PartE.returnTime f' V x : ℝ≥0∞) ∂ν := by
        rw [← hres]
        exact lintegral_congr_ae ((ae_restrict_of_ae hr).mono fun _ h => congrArg _ h)
      _ ≤ ν univ := hkac
  · rw [← hcond] at hint
    apply hint.congr
    filter_upwards [cond_absolutelyContinuous.ae_le hr] with x hx
    exact congrArg (fun n : ℕ => (n : ℝ)) hx.symm

end AhlbergHoffman.A2.PartF.MarkedRecordAux
