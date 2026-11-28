/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Construction

/-! # Stationary limits of finite packing laws -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory ProbabilityTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.Packing

theorem tendsto_twice : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2 * n) tendsto_id

theorem tendsto_endpoint_error :
    Tendsto (fun n : ℕ => 16 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp ht).const_mul (16 : ℝ)

theorem limit_stationary {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    {ν : ProbabilityMeasure State} (hν : Tendsto (fun k => packingLaw P (t k)) atTop (𝓝 ν)) :
    R418.IsStationaryExtension P (ν : Measure State) translate Prod.fst := by
  have hact (z : Vertex) : MeasurePreserving (translate z) (ν : Measure State) (ν : Measure State) := by
    refine ⟨(continuous_translate z).measurable, ?_⟩
    have hh := WeakLimit.map_eq_self_of_tendsto hν (continuous_translate z)
      ((Strict.Calibration.tendsto_boxTranslationError (Strict.Calibration.translationRadius z)).comp
        (tendsto_twice.comp ht))
      (fun k A hA => average_shift_le P (measurable_selectedField (t k)) _ z hA)
    have he := congrArg (fun m : ProbabilityMeasure State => (m : Measure State)) hh
    simpa only [ProbabilityMeasure.toMeasure_map] using he
  have hfactor : MeasurePreserving (Prod.fst : State → Config) (ν : Measure State) P := by
    refine ⟨measurable_fst, ?_⟩
    have hh := WeakLimit.map_eq_of_tendsto hν continuous_fst (κ := ⟨P, inferInstance⟩)
      (fun k => by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        exact packingLaw_fst hP (t k))
    have he := congrArg (fun m : ProbabilityMeasure Config => (m : Measure Config)) hh
    simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using he
  exact ⟨hact, translate_zero, translate_add, hfactor, fun _ _ => rfl⟩

theorem limit_ae_balanced {P : Measure Config} [IsProbabilityMeasure P]
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => packingLaw P (t k)) atTop (𝓝 ν)) :
    ∀ᵐ ξ ∂(ν : Measure State), ∀ x, Balanced ξ.2 x := by
  apply ae_all_iff.2
  intro x
  let A : Set State := {ξ | ¬ Balanced ξ.2 x}
  have hA : IsClopen A := by
    simpa only [A, compl_ofPred] using (isClopen_balanced x).compl
  have hlim : Tendsto (fun k => ((packingLaw P (t k) : Measure State) A).toReal)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun k => ENNReal.toReal_nonneg)
      (fun k => packingLaw_unbalanced_le P (t k) x)
      (tendsto_endpoint_error.comp ht)
  have hweak := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν
    (E := A) (by simp only [hA.frontier_eq, measure_empty])
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hweak
  have hz : ((ν : Measure State) A).toReal = 0 := tendsto_nhds_unique hreal hlim
  have hz' : (ν : Measure State) A = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 hz |>.resolve_right (measure_ne_top _ _)
  have hae := measure_eq_zero_iff_ae_notMem.1 hz'
  filter_upwards [hae] with ξ hξ
  exact not_not.mp hξ

theorem limit_ae_constraints {P : Measure Config} [IsProbabilityMeasure P]
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => packingLaw P (t k)) atTop (𝓝 ν)) :
    ∀ᵐ ξ ∂(ν : Measure State), (∀ x, OutUnique ξ.2 x) ∧ (∀ x, InUnique ξ.2 x) ∧
      (∀ x, Balanced ξ.2 x) ∧ DirectedGeodesics ξ := by
  have hout := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun x : Vertex => {ξ : State | OutUnique ξ.2 x})
    (fun x => (isClopen_outUnique x).isClosed)
    (fun x => Eventually.of_forall fun k => packingLaw_outUnique P (t k) x)
  have hin := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun x : Vertex => {ξ : State | InUnique ξ.2 x})
    (fun x => (isClopen_inUnique x).isClosed)
    (fun x => Eventually.of_forall fun k => packingLaw_inUnique P (t k) x)
  have hgeo := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun p : WalkData => {ξ : State | Follows ξ.2 p.2.2 → IsGeodesic ξ.1 p.2.2})
    (fun p => isClosed_follows_imp_geodesic p.2.2)
    (fun p => Eventually.of_forall fun k => packingLaw_geodesic P (t k) p.2.2)
  filter_upwards [hout, hin, limit_ae_balanced ht hν, hgeo] with ξ ho hi hb hg
  exact ⟨ho, hi, hb, fun u v p => hg ⟨u, v, p⟩⟩

theorem tendsto_occupation_of_limit_empty {P : Measure Config} [IsProbabilityMeasure P]
    {t : ℕ → ℕ} {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => packingLaw P (t k)) atTop (𝓝 ν))
    (he : ∀ᵐ ξ ∂(ν : Measure State), occupied ξ.2 = ∅) :
    Tendsto (fun k => ((packingLaw P (t k) : Measure State) {ξ | 0 ∈ occupied ξ.2}).toReal)
      atTop (𝓝 0) := by
  have hz : (ν : Measure State) {ξ | 0 ∈ occupied ξ.2} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [he] with ξ hξ
    rw [hξ]
    exact Set.notMem_empty _
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν
    (E := {ξ | 0 ∈ occupied ξ.2})
    (by simp only [(isClopen_occupied 0).frontier_eq, measure_empty])
  rw [hz] at hh
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh

end AhlbergHoffman.A2.PartC.Packing
