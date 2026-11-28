/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import AhlbergHoffman.Bigeo.Part1.PeierlsCountAux

/-!
# Measurability of heavy-edge counts

Auxiliary lemmas for the finiteness of the Palm measure: the countable bin approximation of the heavy-edge count is measurable
modulo null sets. All inputs from the rest of the proof are explicit hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem exists_chart_sequence {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {J : Chart} (hJ : IsChart P μ Q J) :
    ∃ qs : ℕ → Slope, range qs = Q ∩ J.arc μ ∧ qs 0 = J.ρl ∧ qs 1 = J.ρr := by
  classical
  have hl : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ Q ∩ J.arc μ := ⟨hJ.2.1, hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  obtain ⟨f, hf⟩ := (hQ.2.1.mono inter_subset_left).exists_eq_range ⟨_, hl⟩
  let qs : ℕ → Slope := fun n => if n = 0 then J.ρl else if n = 1 then J.ρr else f (n - 2)
  refine ⟨qs, ?_, by simp [qs], by simp [qs]⟩
  ext ρ
  constructor
  · rintro ⟨n, rfl⟩
    dsimp [qs]
    split_ifs
    · exact hl
    · exact hr
    · rw [hf]; exact mem_range_self _
  · intro hρ
    obtain ⟨n, rfl⟩ := hf ▸ hρ
    refine ⟨n + 2, ?_⟩
    simp [qs]

theorem finite_origin_edges : Finite {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)} := by
  apply Finite.of_injective (fun e =>
    (⟨(e.val : Sym2 Vertex), grid.edge_mem_incidenceSet_iff.mpr e.property⟩ : grid.incidenceSet 0))
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : grid.incidenceSet 0 => (z : Sym2 Vertex)) h

theorem aemeasurable_heavyEdgeCount (hF303 : Stmt.F303) (hF338 : Stmt.F338)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (hH₀ : 1 ≤ H₀)
    {e : Edge} (he : (0 : Vertex) ∈ (e : Sym2 Vertex)) :
    AEMeasurable (heavyEdgeCount μ C J t₀ H₀ e) P := by
  classical
  obtain ⟨qs, hqs, hq0, hq1⟩ := exists_chart_sequence hQ hJ
  obtain ⟨Ω, hΩ, hΩae, hbin⟩ := hF303 P hP hμ hQ hC hJ.isChartArc
  have hcone : MeasurableSet (heavyConeEvent C J t₀ H₀ e) := by
    change MeasurableSet ({ω : Config | t₀ < (ω e : ℝ)} ∩
      {ω | ∀ u ∈ boxK 1 0, coneHeight C J ω u ≤ (H₀ : EReal)})
    apply (measurableSet_lt measurable_const (by fun_prop)).inter
    apply Measurable.setOf
    apply Measurable.forall
    intro u
    apply measurable_const.imp
    apply measurableSet_setOfPred.mp
    exact measurableSet_le (ConeConfinementAux.measurable_coneHeight (by
        intro r hr
        have hs : r ∈ slopeSet P := by
          have hl := hQ.1 hJ.1
          have hrr := hQ.1 hJ.2.1
          simp only [mem_insert_iff, mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hl
          · exact hrr
          · exact hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.1)
          · exact hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.2.1)
        exact (hC r hs).1.1.1) u) measurable_const
  let A := Q ∩ J.arc μ
  let : Countable A := (hQ.2.1.mono inter_subset_left).to_subtype
  let f : A × A → Slope × Slope := fun ab => (ab.1.val, ab.2.val)
  have hf : Function.Injective f := by
    intro a b h
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  let B (j : ℕ) (ω : Config) : Set (Slope × Slope) :=
    {ab | ab.1 ∈ qs '' Iio j ∧ ab.2 ∈ qs '' Iio j ∧ Chart.r ab.1 < Chart.r ab.2 ∧
      (∀ c ∈ qs '' Iio j, ¬ (Chart.r ab.1 < Chart.r c ∧ Chart.r c < Chart.r ab.2)) ∧
      ∃ q ∈ Qbi₀ ω 0 (J.openBin μ ab.1 ab.2), UsesEdge q e}
  have hB (j : ℕ) : AEMeasurable (fun ω => ((B j ω).encard : ℝ≥0∞)) P := by
    let D (ω : Config) : Set (A × A) := {ab | ω ∈ Ω ∧ f ab ∈ B j ω}
    have hDm : Measurable D := by
      change Measurable (fun ω (ab : A × A) => ω ∈ Ω ∧ f ab ∈ B j ω)
      apply measurable_pi_iff.mpr
      intro ab
      apply measurableSet_setOfPred.mp
      by_cases hab : Chart.r (ab.1 : Slope) < Chart.r (ab.2 : Slope)
      · have hb := (hbin 0 ab.1 ab.2
          ⟨ab.1.property.1, ab.1.property.2, ab.2.property.1, ab.2.property.2, hab⟩
          [] (by simp [IsSimplePathFrom])).2.1 e he
        have hh := (MeasurableSet.const (α := Config)
          ((ab.1 : Slope) ∈ qs '' Iio j ∧ (ab.2 : Slope) ∈ qs '' Iio j ∧
            Chart.r (ab.1 : Slope) < Chart.r (ab.2 : Slope) ∧
            ∀ c ∈ qs '' Iio j, ¬ (Chart.r (ab.1 : Slope) < Chart.r c ∧ Chart.r c < Chart.r (ab.2 : Slope)))).inter hb
        have heq : {ω | ω ∈ Ω ∧ f ab ∈ B j ω} =
            {ω : Config | (ab.1 : Slope) ∈ qs '' Iio j ∧ (ab.2 : Slope) ∈ qs '' Iio j ∧
              Chart.r (ab.1 : Slope) < Chart.r (ab.2 : Slope) ∧
              ∀ c ∈ qs '' Iio j, ¬ (Chart.r (ab.1 : Slope) < Chart.r c ∧ Chart.r c < Chart.r (ab.2 : Slope))} ∩
            {ω | ω ∈ Ω ∧ ∃ q ∈ Qbi ω 0 (J.openBin μ ab.1 ab.2) [], UsesEdge q e} := by
          ext ω
          change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _ ∧ _ ∧ _) ∧ _ ∧ _)
          tauto
        exact (congrArg (fun s : Set Config => MeasurableSet s) heq).mpr hh
      · have hd : {ω | ab ∈ D ω} = ∅ := by ext ω; simp [D, B, f, hab]
        have hem : MeasurableSet {ω | ab ∈ D ω} :=
          (congrArg (fun s : Set Config => MeasurableSet s) hd).mpr MeasurableSet.empty
        exact hem
    have hm : Measurable (fun ω => ((D ω).encard : ℝ≥0∞)) :=
      (measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp (measurable_encard.comp hDm)
    apply hm.aemeasurable.congr
    filter_upwards [hΩae] with ω hω
    have hsub : B j ω ⊆ range f := by
      intro ab hab
      have hmem (ρ : Slope) (hρ : ρ ∈ qs '' Iio j) : ρ ∈ A := by
        obtain ⟨n, _, rfl⟩ := hρ
        change qs n ∈ Q ∩ J.arc μ
        rw [← hqs]
        exact mem_range_self n
      exact ⟨(⟨ab.1, hmem _ hab.1⟩, ⟨ab.2, hmem _ hab.2.1⟩), rfl⟩
    have hD : D ω = f ⁻¹' B j ω := by ext ab; simp [D, hω]
    change ((D ω).encard : ℝ≥0∞) = ((B j ω).encard : ℝ≥0∞)
    rw [hD, encard_preimage_of_injective_subset_range hf hsub]
  have happ : AEMeasurable (fun ω => ⨆ j : ℕ,
      (heavyConeEvent C J t₀ H₀ e).indicator (fun ω => ((B j ω).encard : ℝ≥0∞)) ω) P :=
    AEMeasurable.iSup fun j => (hB j).indicator hcone
  apply happ.congr
  filter_upwards [hF338 P hP hμ hQ hC hJ hc hH₀ he hqs hq0 hq1] with ω hω
  exact hω.symm

end PalmSystemAux
end AhlbergHoffman.A2.PartF
