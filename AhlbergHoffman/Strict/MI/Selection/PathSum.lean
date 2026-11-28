/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.SumTail
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-! # The coordinate-cost tail on actual finite lattice paths -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- Traversed edges in order, with multiplicity. -/
def walkEdges {u v : ℤ × ℤ} (path : grid.Walk u v) : List Edge :=
  path.darts.map fun d => ⟨d.edge, d.edge_mem⟩

theorem length_walkEdges {u v : ℤ × ℤ} (path : grid.Walk u v) :
    (walkEdges path).length = path.length := by
  simp only [walkEdges, List.length_map, SimpleGraph.Walk.length_darts]

theorem nodup_walkEdges {u v : ℤ × ℤ} {path : grid.Walk u v} (hp : path.IsPath) :
    (walkEdges path).Nodup := by
  apply List.Nodup.of_map Subtype.val
  simpa [walkEdges, SimpleGraph.Walk.edges, Function.comp_def] using hp.isTrail.edges_nodup

theorem walkCost_eq_sum_walkEdges (ω : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    (walkCost ω path : ℝ) = ∑ i : Fin (walkEdges path).length, (ω ((walkEdges path).get i) : ℝ) := by
  have hcost : (walkCost ω path : ℝ) = ((walkEdges path).map fun e => (ω e : ℝ)).sum := by
    simp only [walkCost, walkEdges, NNReal.coe_list_sum, List.map_map]
    rfl
  rw [hcost, ← List.sum_ofFn]
  apply congrArg List.sum
  exact (List.ofFn_getElem_eq_map (walkEdges path) (fun e => (ω e : ℝ))).symm

/-- The source truncation bound with exactly the actual number of path edges. -/
theorem measure_walkCost_gt_two_mul_le {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun u : ℝ≥0 => (u : ℝ)) F) {u v : ℤ × ℤ}
    (path : grid.Walk u v) (hpath : path.IsPath) {p t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (ht : 0 < t) (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞)
    (hmean : (path.length : ℝ) * meanWeight F ≤ t) :
    P {ω | 2 * t < (walkCost ω path : ℝ)} ≤
      ENNReal.ofReal (2 * path.length * (∫ u : ℝ≥0, (u : ℝ) ^ p ∂F) / t ^ p) := by
  have hmean' : ((walkEdges path).length : ℝ) * meanWeight F ≤ t := by
    simpa only [length_walkEdges] using hmean
  have h := measure_sum_gt_two_mul_le hPF hF (walkEdges path).get
    (nodup_walkEdges hpath).injective_get hp hp₂ ht hMoment hmean'
  simpa only [← walkCost_eq_sum_walkEdges, length_walkEdges] using h

end AhlbergHoffman.Strict.MI
