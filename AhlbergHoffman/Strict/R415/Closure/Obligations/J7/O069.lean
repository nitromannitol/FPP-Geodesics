/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O041
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O042
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O043
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O044
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O045
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O046
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O047
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O048
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O049
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O050
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O051
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O052
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O053
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O054
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O055
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O056
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O057
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O058
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O059
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O060
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O061
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O062
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O063
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O064
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Assembly
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `source_record_assembly`. `phasedRecordAt` uses `phasedRowDatum` at every endpoint;
the row and reference gauges are both phased. `record_cost_sum` telescopes these same data;
`source_record_assembly` consumes the record clauses, with no phase-free gauge adapter. -/
theorem source_record_assembly_obligation
    (_hO041 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.unmarked_endpoint_wall_contact)
    (_hO042 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.reference_datum_cut_bound)
    (_hO043 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.row_datum_cut_bound)
    (_hO044 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.source_unmarked_link_sum)
    (_hO045 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.source_piece_tunnel_bound)
    (_hO046 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.retained_source_order)
    (_hO047 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.retained_source_box)
    (_hO048 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.retained_source_multiplicity)
    (_hO049 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.retained_source_tour)
    (hO050 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_links_length)
    (hO051 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_unclipped)
    (hO052 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_tunnel)
    (hO053 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_tunnel_nonneg)
    (hO054 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_cutError_nonneg)
    (hO055 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_cost_sum)
    (hO056 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_irregular_card)
    (hO057 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_columns_increasing)
    (hO058 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_columns_eq)
    (hO059 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_rows_eq)
    (hO060 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_omitted_subset)
    (hO061 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_omitted_card)
    (hO062 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_variation)
    (hO063 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_link_count)
    (hO064 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.record_tail_domination) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  {t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants}
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ))
  (I :
    AhlbergHoffman.Strict.R415.Integrator.Run P p
      (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t))
  (_hinit : AhlbergHoffman.Strict.R415.Closure.initialBounds hPF hp hMoment hμ I) (ω : I.Ω)
  (_hω : ω ∈ AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I) (a : Fin (↑I.plan.links : ℕ)),
  ∃ (E : AhlbergHoffman.Strict.R415.Recipes.Extraction.Record),
    E.columns = AhlbergHoffman.Strict.R415.Closure.columnsAt hPF hp hMoment hμ I a ∧
      E.Spec (fun (j : ℕ) (k : ℤ) => AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRecipeRows hPF hp hMoment hμ I a j k ω)
          I.plan.q (I.plan.e * (↑I.N : ℝ)) (I.plan.a₀ * (↑I.N : ℝ))
          (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I (0 : Fin (2 : ℕ))).δ
          (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I (0 : Fin (2 : ℕ))).η (2 : ℝ) ∧
        I.plan.c * (↑I.N : ℝ) ≤ (↑E.columns : ℝ) - (↑E.omitted.card : ℝ) ∧
          ENNReal.ofReal
              (∑ i : Fin E.k,
                (AhlbergHoffman.Strict.R415.P7.tailCharge I.plan.T (E.tunnel i) +
                  AhlbergHoffman.Strict.R415.P7.tailCharge I.plan.T (E.cutError i))) ≤
            (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I).tail a ω := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ t hnumeric I hinit ω hω a
  have hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ) :=
    hnumeric.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)
  have hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := by
    have h : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣
        Recipes.Primary.phaseDivisor I.plan * Integrator.PhaseArithmetic.phaseDivisor I.plan :=
      dvd_mul_left _ _
    exact h.trans hinit.1
  set o := Recipes.Links.templateOrientation I a with ho
  have hmet := Proofs.PilotRecords.environment_mem_metricAt hPF hp hMoment hμ I hω o a rfl
  obtain ⟨γ, hgeo, hlen, N, marks, hN, hres, Mf, fp, hMf⟩ :=
    Proofs.PilotRecords.exists_source_geodesic_data hPF hp hMoment hμ hnumeric I hinit o ω hmet
  have h11 := hnumeric.2.2.2.2.2.2.2.2.2.2.1 I.f I.request o
  set cuts := cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω
    (regular_of_cut hPF hp hMoment hμ I hω) with hcuts
  set E := phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω with hE
  have hom : (E.omitted.card : ℝ) ≤ (fineAt hPF hp hMoment hμ I 0).η * (E.columns : ℝ) := by
    have h : (E.omitted.card : ℝ) ≤ (fineAt hPF hp hMoment hμ I o).η * (E.columns : ℝ) :=
      hO061 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN fp
        marks hres a rfl
    rw [← h11.2.1]
    exact h
  have hvar : (P4.rowVariation E.columns E.row : ℝ) ≤
      (fineAt hPF hp hMoment hμ I 0).δ * (E.columns : ℝ) := by
    have h : (P4.rowVariation E.columns E.row : ℝ) ≤
        (fineAt hPF hp hMoment hμ I o).δ * (E.columns : ℝ) :=
      hO062 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN fp
        marks hres a rfl
    rw [← h11.1]
    exact h
  refine ⟨E, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hom, hvar, ?_⟩, ?_, ?_⟩
  · exact hO050 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO051 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO052 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO053 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO054 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO055 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO056 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO057 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO058 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO059 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact hO060 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl
  · exact Proofs.PilotRecords.phasedRecord_first_row hPF hp hMoment hμ hnumeric I hinit o γ ω hmet
      hgeo hlen hMf hN cuts hres fp
  · exact hO063 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres
  · exact hO064 hPF hp hMoment hAtom hμ I hdiv hfine hinit.1 hinit.2 o γ ω hω hgeo hlen hMf hN
      fp marks hres a rfl

/-- Discharge the previously listed source lemmas. -/
theorem source_record_assembly :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  {t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants}
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ))
  (I :
    AhlbergHoffman.Strict.R415.Integrator.Run P p
      (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t))
  (_hinit : AhlbergHoffman.Strict.R415.Closure.initialBounds hPF hp hMoment hμ I) (ω : I.Ω)
  (_hω : ω ∈ AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I) (a : Fin (↑I.plan.links : ℕ)),
  ∃ (E : AhlbergHoffman.Strict.R415.Recipes.Extraction.Record),
    E.columns = AhlbergHoffman.Strict.R415.Closure.columnsAt hPF hp hMoment hμ I a ∧
      E.Spec (fun (j : ℕ) (k : ℤ) => AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRecipeRows hPF hp hMoment hμ I a j k ω)
          I.plan.q (I.plan.e * (↑I.N : ℝ)) (I.plan.a₀ * (↑I.N : ℝ))
          (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I (0 : Fin (2 : ℕ))).δ
          (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I (0 : Fin (2 : ℕ))).η (2 : ℝ) ∧
        I.plan.c * (↑I.N : ℝ) ≤ (↑E.columns : ℝ) - (↑E.omitted.card : ℝ) ∧
          ENNReal.ofReal
              (∑ i : Fin E.k,
                (AhlbergHoffman.Strict.R415.P7.tailCharge I.plan.T (E.tunnel i) +
                  AhlbergHoffman.Strict.R415.P7.tailCharge I.plan.T (E.cutError i))) ≤
            (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I).tail a ω :=
  source_record_assembly_obligation @AhlbergHoffman.Strict.R415.Closure.unmarked_endpoint_wall_contact @AhlbergHoffman.Strict.R415.Closure.reference_datum_cut_bound @AhlbergHoffman.Strict.R415.Closure.row_datum_cut_bound @AhlbergHoffman.Strict.R415.Closure.source_unmarked_link_sum @AhlbergHoffman.Strict.R415.Closure.source_piece_tunnel_bound @AhlbergHoffman.Strict.R415.Closure.retained_source_order @AhlbergHoffman.Strict.R415.Closure.retained_source_box @AhlbergHoffman.Strict.R415.Closure.retained_source_multiplicity @AhlbergHoffman.Strict.R415.Closure.retained_source_tour @AhlbergHoffman.Strict.R415.Closure.record_links_length @AhlbergHoffman.Strict.R415.Closure.record_unclipped @AhlbergHoffman.Strict.R415.Closure.record_tunnel @AhlbergHoffman.Strict.R415.Closure.record_tunnel_nonneg @AhlbergHoffman.Strict.R415.Closure.record_cutError_nonneg @AhlbergHoffman.Strict.R415.Closure.record_cost_sum @AhlbergHoffman.Strict.R415.Closure.record_irregular_card @AhlbergHoffman.Strict.R415.Closure.record_columns_increasing @AhlbergHoffman.Strict.R415.Closure.record_columns_eq @AhlbergHoffman.Strict.R415.Closure.record_rows_eq @AhlbergHoffman.Strict.R415.Closure.record_omitted_subset @AhlbergHoffman.Strict.R415.Closure.record_omitted_card @AhlbergHoffman.Strict.R415.Closure.record_variation @AhlbergHoffman.Strict.R415.Closure.record_link_count @AhlbergHoffman.Strict.R415.Closure.record_tail_domination

end AhlbergHoffman.Strict.R415.Closure
