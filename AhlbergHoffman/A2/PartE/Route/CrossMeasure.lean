/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossGood
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked

/-!
# The crossing measure `M` is finite and `S`, `S⁻¹` preserve it

`M = crossMeasure P D Ω` is the corner-flux current `μ` restricted to `Σ_cross`. The current is finite and the
translated predecessor and successor preserve it and invert each other almost surely (the closed corner-flux
development `PartB.CornerFlux.Current`). The restriction to `Σ_cross = {q = 0, ω ∈ Ω, t ∈ 𝒟(ω)}` is harmless:
`μ`-almost surely `q = 0` and `t ∈ 𝒟(ω)` on `{ω ∈ Ω}` (`crossGood_ae_levelMeasure`), so `Σ_cross` agrees `μ`-almost
everywhere with `{q = 0, ω ∈ Ω}`, which is invariant under the maps because `Ω` is shift invariant.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartB.CornerFlux.CrossingState PartD

/-- The reference states with environment in `Ω` (a measurable set, equal to `Σ_cross` modulo the current). -/
private def crossMeasure_refSet (D : VarData) (Ω : Set Config) : Set (CrossState D) :=
  {ξ | ξ.q = 0 ∧ ξ.ω ∈ Ω}

private theorem crossMeasure_refSet_measurable {D : VarData} {Ω : Set Config}
    (hΩ : MeasurableSet Ω) : MeasurableSet (crossMeasure_refSet D Ω) := by
  have h0 : MeasurableSet {ξ : CrossState D | ξ.q = 0} :=
    (coord_measurable.snd.snd.snd.fst) (measurableSet_singleton (0 : Vertex))
  have h1 : MeasurableSet {ξ : CrossState D | ξ.ω ∈ Ω} := (coord_measurable.fst) hΩ
  exact h0.inter h1

private theorem crossMeasure_pred_mem {D : VarData} {Ω : Set Config}
    (hinv : ∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω ↔ ω ∈ Ω) {ξ : CrossState D}
    (hq : ξ.q = 0) :
    translatedPredecessor D.L D.b ξ ∈ crossMeasure_refSet D Ω ↔ ξ ∈ crossMeasure_refSet D Ω := by
  by_cases h : Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ξ).q ξ.ω ξ.t
  · rw [translatedPredecessor_of h]
    simp [crossMeasure_refSet, translateState, hq, hinv]
  · rw [translatedPredecessor_of_not h]

private theorem crossMeasure_succ_mem {D : VarData} {Ω : Set Config}
    (hinv : ∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω ↔ ω ∈ Ω) {ξ : CrossState D}
    (hq : ξ.q = 0) :
    translatedSuccessor D.L D.b ξ ∈ crossMeasure_refSet D Ω ↔ ξ ∈ crossMeasure_refSet D Ω := by
  by_cases h : Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ξ).q ξ.ω ξ.t
  · rw [translatedSuccessor_of h]
    simp [crossMeasure_refSet, translateState, hq, hinv]
  · rw [translatedSuccessor_of_not h]

/-- The states of `{ω ∈ Ω}` at a bad time form a null set of the current. -/
private theorem crossMeasure_bad_null (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    currentMeasure P D.L D.b {ξ : CrossState D | ξ.ω ∈ Ω ∧ ξ.t ∉ D.goodTimes ξ.ω} = 0 := by
  have hd := hD.family.deriv_measurable
  have hL := hD.family.length_measurable
  have hae := crossGood_ae_levelMeasure hD hΩ
  have hmeas : MeasurableSet {ξ : CrossState D | ξ.ω ∈ Ω ∧ ξ.t ∉ D.goodTimes ξ.ω} := by
    have hq : Measurable (fun ξ : CrossState D => (ξ.ω, ξ.t)) :=
      coord_measurable.fst.prodMk coord_measurable.snd.fst
    have h1 : MeasurableSet ({q : Config × ℝ | q.1 ∈ Ω ∧ q.2 ∉ D.goodTimes q.1}) := by
      have : {q : Config × ℝ | q.1 ∈ Ω ∧ q.2 ∉ D.goodTimes q.1} =
          (Prod.fst ⁻¹' Ω) \ {q : Config × ℝ | q.1 ∈ Ω ∧ q.2 ∈ D.goodTimes q.1} := by
        ext q
        simp only [mem_ofPred_eq, Set.mem_sdiff, mem_preimage]
        tauto
      rw [this]
      exact (hΩ.measurableSet.preimage measurable_fst).diff (crossGood_measurableSet hD hΩ)
    exact hq h1
  rw [currentMeasure_apply P hd hL hmeas]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine measure_mono_null (t := {p : LevelBase | ¬ (p.1 ∈ Ω → p.2.1 ∈ D.goodTimes p.1)}) ?_
    (ae_iff.1 hae)
  intro p hp
  obtain ⟨hpO, hn⟩ := mem_pull.1 hp
  exact fun h => hn.2 (h hn.1)

private theorem crossMeasure_crossSet_ae_eq (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    crossSet D Ω =ᵐ[currentMeasure P D.L D.b] crossMeasure_refSet D Ω := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have : crossSet D Ω \ crossMeasure_refSet D Ω = ∅ := by
      ext ξ
      simp only [Set.mem_sdiff, crossSet, crossMeasure_refSet, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨h1, h2, _⟩, h3⟩
      exact h3 ⟨h1, h2⟩
    rw [this]
    exact measure_empty
  · refine measure_mono_null (t := {ξ : CrossState D | ξ.ω ∈ Ω ∧ ξ.t ∉ D.goodTimes ξ.ω}) ?_
      (crossMeasure_bad_null P hD hΩ)
    intro ξ hξ
    exact ⟨hξ.1.2, fun h => hξ.2 ⟨hξ.1.1, hξ.1.2, h⟩⟩

/-- A measure preserving map preserves the restriction to a measurable set that it leaves invariant modulo the
measure. -/
private theorem crossMeasure_restrict_preserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (hT : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A)
    (hinv : T ⁻¹' A =ᵐ[μ] A) : MeasurePreserving T (μ.restrict A) (μ.restrict A) := by
  have h := hT.restrict_preimage hA
  rwa [Measure.restrict_congr_set hinv] at h

/-- `M = crossMeasure P D Ω` is finite, `S = crossStep D` and `S⁻¹ = crossBack D` preserve `M`, and
`S⁻¹ ∘ S = S ∘ S⁻¹ = id` `M`-almost surely. -/
theorem crossMeasure_finite_measurePreserving_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D)
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    IsFiniteMeasure (crossMeasure P D Ω) ∧
      MeasurePreserving (crossStep D) (crossMeasure P D Ω) (crossMeasure P D Ω) ∧
      MeasurePreserving (crossBack D) (crossMeasure P D Ω) (crossMeasure P D Ω) ∧
      ∀ᵐ ξ ∂(crossMeasure P D Ω), crossBack D (crossStep D ξ) = ξ ∧ crossStep D (crossBack D ξ) = ξ := by
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have hfin : ∀ i, levelMeasure P D.L (OutSet D.L D.b i) < ∞ :=
    levelMeasure_outSet_lt_top P hP hfam hpath
  have hMfin : IsFiniteMeasure (currentMeasure P D.L D.b) := ⟨by
    rw [currentMeasure_apply P hd hL MeasurableSet.univ]
    exact ENNReal.sum_lt_top.2 fun i _ =>
      lt_of_le_of_lt (measure_mono (pull_subset i _)) (hfin i)⟩
  have hS := measurePreserving_translatedSuccessor P hP hfam hpath hshift
  have hR := measurePreserving_translatedPredecessor P hP hfam hpath hshift
  have horb := currentMeasure_orbitSet_compl P hP hfam hpath hshift
  have hae : ∀ᵐ ξ ∂currentMeasure P D.L D.b, ξ ∈ OrbitSet D.L D.b := by
    rw [ae_iff]; exact horb
  have hq0 : ∀ᵐ ξ ∂currentMeasure P D.L D.b, ξ.q = 0 := by
    filter_upwards [hae] with ξ hξ using (hξ 0).1.1
  have hA := crossMeasure_refSet_measurable (D := D) hΩ.measurableSet
  have hRinv : translatedPredecessor D.L D.b ⁻¹' crossMeasure_refSet D Ω =ᵐ[currentMeasure P D.L D.b]
      crossMeasure_refSet D Ω := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hq0] with ξ hξ
    exact crossMeasure_pred_mem hΩ.invariant hξ
  have hSinv : translatedSuccessor D.L D.b ⁻¹' crossMeasure_refSet D Ω =ᵐ[currentMeasure P D.L D.b]
      crossMeasure_refSet D Ω := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hq0] with ξ hξ
    exact crossMeasure_succ_mem hΩ.invariant hξ
  have hcross : crossMeasure P D Ω = (currentMeasure P D.L D.b).restrict (crossMeasure_refSet D Ω) :=
    Measure.restrict_congr_set (crossMeasure_crossSet_ae_eq P hD hΩ)
  rw [hcross]
  refine ⟨inferInstance, crossMeasure_restrict_preserving hR hA hRinv,
    crossMeasure_restrict_preserving hS hA hSinv, ?_⟩
  refine ae_restrict_of_ae ?_
  filter_upwards [hae] with ξ hξ
  exact ⟨(hξ 0).1.2.2, (hξ 0).1.2.1⟩

end AhlbergHoffman.A2.PartE
