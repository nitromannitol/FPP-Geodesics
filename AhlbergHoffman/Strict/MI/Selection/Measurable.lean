/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.Code
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable versions of the selected clipped geodesics

Selection is characterized on its full-measure existence set. A measurable extension supplies a
version on the ambient configuration space, without asserting minimization on exceptional inputs.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem measurableSet_isSelectedGeodesic (M : ℝ≥0∞) {u v : ℤ × ℤ}
    (path : grid.Walk u v) : MeasurableSet {ω | IsSelectedGeodesic ω M path} := by
  classical
  have hmin : MeasurableSet {ω | ∀ other : grid.Walk u v,
      clippedWalkCost ω M path ≤ clippedWalkCost ω M other} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun other =>
      measurableSet_le (measurable_clippedWalkCost M path) (measurable_clippedWalkCost M other)
  have hcode : MeasurableSet {ω | ∀ other : grid.Walk u v, other.IsPath →
      clippedWalkCost ω M other = clippedWalkCost ω M path → walkCode path ≤ walkCode other} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro other
    by_cases hp : other.IsPath
    · by_cases hc : walkCode path ≤ walkCode other
      · simpa only [hp, hc, implies_true, Set.ofPred_true] using MeasurableSet.univ
      · simpa only [hp, hc, true_implies, imp_false, ← Set.compl_ofPred] using
          (measurableSet_eq_fun (measurable_clippedWalkCost M other)
            (measurable_clippedWalkCost M path)).compl
    · simpa only [hp, false_implies, Set.ofPred_true] using MeasurableSet.univ
  by_cases hp : path.IsPath
  · simpa only [IsSelectedGeodesic, hp, true_and, Set.ofPred_and] using hmin.inter hcode
  · simpa only [IsSelectedGeodesic, hp, false_and, Set.ofPred_false] using MeasurableSet.empty

/-- A measurable version which is the first minimizer on the entire existence set.
This law-free version is also defined on environments with one coordinate forced. -/
theorem exists_measurable_selected_version (M : ℝ≥0∞) (u v : ℤ × ℤ) :
    ∃ γ : Config → grid.Walk u v,
      (∀ path : grid.Walk u v, MeasurableSet {ω | γ ω = path}) ∧
      ∀ ω, (∃ path : grid.Walk u v, IsSelectedGeodesic ω M path) →
        IsSelectedGeodesic ω M (γ ω) := by
  classical
  let : MeasurableSpace (grid.Walk u v) := ⊤
  let S : Set Config := {ω | ∃ path : grid.Walk u v, IsSelectedGeodesic ω M path}
  have hS : MeasurableSet S := by
    change MeasurableSet {ω | ∃ path : grid.Walk u v, IsSelectedGeodesic ω M path}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun path => measurableSet_isSelectedGeodesic M path
  let f : S → grid.Walk u v := fun ω => Classical.choose ω.property
  have hfsel (ω : S) : IsSelectedGeodesic ω.val M (f ω) := Classical.choose_spec ω.property
  have hfm : Measurable f := by
    apply measurable_to_countable'
    intro path
    have hset : f ⁻¹' {path} = Subtype.val ⁻¹' {ω | IsSelectedGeodesic ω M path} := by
      ext ω
      constructor
      · intro h
        rw [← h]
        exact hfsel ω
      · intro h
        exact isSelectedGeodesic_unique (hfsel ω) h
    rw [hset]
    exact (measurableSet_isSelectedGeodesic M path).preimage measurable_subtype_coe
  have hne : Nonempty (grid.Walk u v) := by
    obtain ⟨path, _, _⟩ := CurvatureVariance.Infra.FPP.exists_isPath_length_eq_l1Dist
      (Bridge.toVertex u) (Bridge.toVertex v)
    exact ⟨(Bridge.walkEquiv u v).symm path⟩
  obtain ⟨γ, hγm, hγf⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend hfm
    (fun _ => hne)
  refine ⟨γ, fun path => ?_, ?_⟩
  · change MeasurableSet (γ ⁻¹' {path})
    exact hγm (MeasurableSpace.measurableSet_top : MeasurableSet ({path} : Set (grid.Walk u v)))
  intro ω hωS
  have hval : γ ω = f ⟨ω, hωS⟩ := congrFun hγf ⟨ω, hωS⟩
  rw [hval]
  exact hfsel ⟨ω, hωS⟩

/-- For each fixed positive level and each pair, there is a measurable selected-geodesic version. -/
theorem exists_measurable_selected_geodesic {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) {M : ℝ≥0∞} (hM : 0 < M)
    (u v : ℤ × ℤ) :
    ∃ γ : Config → grid.Walk u v,
      (∀ path : grid.Walk u v, MeasurableSet {ω | γ ω = path}) ∧
      ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω) := by
  obtain ⟨γ, hm, hsel⟩ := exists_measurable_selected_version M u v
  refine ⟨γ, hm, ?_⟩
  filter_upwards [ae_exists_clipped_minimizer hPF hAtom hM] with ω hω
  exact hsel ω (exists_isSelectedGeodesic (hω u v))

end AhlbergHoffman.Strict.MI
