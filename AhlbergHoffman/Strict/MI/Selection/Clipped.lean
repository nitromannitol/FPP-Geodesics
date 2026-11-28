/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Shape.Means
public import AhlbergHoffman.Strict.Statements.Percolation.LongPathsCheap
import AhlbergHoffman.Strict.Infra.Shape.Law

/-!
# Clipped configurations and existence of clipped minimizers

Finite original weights make every clipped edge finite, including the level `M = ∞`. Positive
clipping preserves the zero atom.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- Clipping of one finite weight at a finite or infinite level. -/
def clipWeight (M : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t : ℝ≥0∞) M).toNNReal

/-- Apply the same clipping level to every edge. -/
def clipConfig (M : ℝ≥0∞) (ω : Config) : Config := fun e => clipWeight M (ω e)

theorem measurable_clipWeight (M : ℝ≥0∞) : Measurable (clipWeight M) :=
  (measurable_id.coe_nnreal_ennreal.min measurable_const).ennreal_toNNReal

theorem measurable_clipConfig (M : ℝ≥0∞) : Measurable (clipConfig M) :=
  measurable_pi_iff.mpr fun e => (measurable_clipWeight M).comp (measurable_pi_apply e)

theorem coe_clipWeight (M : ℝ≥0∞) (t : ℝ≥0) :
    (clipWeight M t : ℝ≥0∞) = min (t : ℝ≥0∞) M :=
  ENNReal.coe_toNNReal (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.coe_lt_top))

theorem clippedWalkCost_eq (ω : Config) (M : ℝ≥0∞) {u v : ℤ × ℤ}
    (path : grid.Walk u v) :
    clippedWalkCost ω M path = (walkCost (clipConfig M ω) path : ℝ) := by
  rw [clippedWalkCost, walkCost, NNReal.coe_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, clipConfig, clipWeight, ENNReal.coe_toNNReal_eq_toReal]

theorem measurable_clippedWalkCost (M : ℝ≥0∞) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    Measurable (fun ω => clippedWalkCost ω M path) := by
  simp_rw [clippedWalkCost_eq]
  exact (AhlbergHoffman.Shape.measurable_walkCost path).coe_nnreal_real.comp
    (measurable_clipConfig M)

theorem clipWeight_eq_zero {M : ℝ≥0∞} (hM : 0 < M) (t : ℝ≥0) :
    clipWeight M t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have hmin : min (t : ℝ≥0∞) M = 0 := by
      rw [← coe_clipWeight M t, h, ENNReal.coe_zero]
    by_contra ht
    have ht0 : (0 : ℝ≥0∞) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
    exact (lt_min ht0 hM).ne' hmin
  · rintro rfl
    rw [clipWeight, ENNReal.coe_zero,
      min_eq_left (show (0 : ℝ≥0∞) ≤ M from bot_le), ENNReal.toNNReal_zero]

theorem map_clipWeight_zero (F : Measure ℝ≥0) {M : ℝ≥0∞} (hM : 0 < M) :
    F.map (clipWeight M) {0} = F {0} := by
  rw [Measure.map_apply (measurable_clipWeight M) (measurableSet_singleton 0)]
  congr 1
  ext t
  simp only [mem_preimage, mem_singleton_iff, clipWeight_eq_zero hM]

theorem isIIDWeights_map_clipConfig {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (M : ℝ≥0∞) :
    IsIIDWeights (P.map (clipConfig M)) (F.map (clipWeight M)) := by
  have hPeq : P = Measure.infinitePi fun _ : Edge => F :=
    eq_infinitePi_of_iIndepFun hPF.1 hPF.2
  have hmap : P.map (clipConfig M) = Measure.infinitePi fun _ : Edge => F.map (clipWeight M) := by
    rw [hPeq]
    exact Measure.infinitePi_map_pi _ fun _ => measurable_clipWeight M
  rw [hmap]
  refine ⟨iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id, fun e => ?_⟩
  exact ⟨(measurable_pi_apply e).aemeasurable, Measure.infinitePi_map_eval _ e⟩

/-- Almost-sure existence for each fixed positive clipping level, simultaneously in all pairs. -/
theorem ae_exists_clipped_minimizer {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) {M : ℝ≥0∞} (hM : 0 < M) :
    ∀ᵐ ω ∂P, ∀ u v : ℤ × ℤ, ∃ path : grid.Walk u v, path.IsPath ∧
      ∀ other : grid.Walk u v, clippedWalkCost ω M path ≤ clippedWalkCost ω M other := by
  have : IsProbabilityMeasure (F.map (clipWeight M)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clipWeight M).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (clipConfig M)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clipConfig M).aemeasurable).mpr inferInstance
  have h0 : (F.map (clipWeight M)) {0} <
      ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
    rw [map_clipWeight_zero F hM]
    exact Shape.measure_zero_lt_bondCriticalProb F hAtom
  have h := Bridge.ae_exists_isPath_isGeodesic (F.map (clipWeight M)) h0
    (P.map (clipConfig M)) (isIIDWeights_map_clipConfig hPF M)
  have hmp : MeasurePreserving (clipConfig M) P (P.map (clipConfig M)) :=
    ⟨measurable_clipConfig M, rfl⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with ω hω u v
  obtain ⟨path, hpath, hcost⟩ := hω u v
  refine ⟨path, hpath, fun other => ?_⟩
  rw [clippedWalkCost_eq, clippedWalkCost_eq, hcost]
  exact NNReal.coe_le_coe.mpr (AhlbergHoffman.Shape.passageTime_le_walkCost _ other)

end AhlbergHoffman.Strict.MI
