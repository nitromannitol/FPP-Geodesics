/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.Tracking
public import Mathlib.MeasureTheory.Function.L2Space
import AhlbergHoffman.R413.Travel.Lemma4
import AhlbergHoffman.Infra.RayGlue

/-! # Short competitors with uniform second moments

This uses the four local bypasses of the
estimates on mean passage times. Every chosen competitor has at most nine edge occurrences.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem exists_minCost4_eq {u v : ℤ × ℤ} (paths : Fin 4 → grid.Walk u v) (ω : Config) :
    ∃ i, walkCost ω (paths i) = Shape.minCost4 paths ω := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => walkCost ω (paths i))
    Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · exact le_min (le_min (hi 0 (Finset.mem_univ _)) (hi 1 (Finset.mem_univ _)))
      (le_min (hi 2 (Finset.mem_univ _)) (hi 3 (Finset.mem_univ _)))
  · fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

theorem memLp_two_of_lintegral_sq_lt_top {P : Measure Config} {ℓ : Config → ℝ≥0}
    (hℓ : Measurable ℓ) (hi : ∫⁻ ω, (ℓ ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    MemLp (fun ω => (ℓ ω : ℝ)) 2 P := by
  apply (memLp_two_iff_integrable_sq hℓ.coe_nnreal_real.aestronglyMeasurable).2
  have hh : Integrable (fun ω => ((ℓ ω ^ 2 : ℝ≥0) : ℝ)) P := by
    refine ⟨(hℓ.pow_const 2).coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofNNReal]
    simpa only [ENNReal.coe_pow] using hi
  simpa only [NNReal.coe_pow] using hh

theorem integral_sq_le_of_lintegral {P : Measure Config} {ℓ : Config → ℝ≥0}
    (hℓ : Measurable ℓ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hi : ∫⁻ ω, (ℓ ω : ℝ≥0∞) ^ 2 ∂P ≤ K) :
    (∫ ω, (ℓ ω : ℝ) ^ 2 ∂P) ≤ K.toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P (fun _ => sq_nonneg _))
    (hℓ.coe_nnreal_real.pow_const 2).aestronglyMeasurable]
  have he : (fun ω => ENNReal.ofReal ((ℓ ω : ℝ) ^ 2)) = fun ω => (ℓ ω : ℝ≥0∞) ^ 2 := by
    funext ω
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [he]
  exact ENNReal.toReal_mono hK hi

theorem exists_local_step_cost {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {u v : ℤ × ℤ} (huv : grid.Adj u v) :
    ∃ ℓ : Config → ℝ≥0, Measurable ℓ ∧ MemLp (fun ω => (ℓ ω : ℝ)) 2 P ∧
      (∫ ω, (ℓ ω : ℝ) ^ 2 ∂P) ≤ (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal ∧
      ∀ ω, ∃ path : grid.Walk u v, path.length ≤ 9 ∧ walkCost ω path = ℓ ω := by
  have hK : 9 ^ 6 * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) < ∞ :=
    ENNReal.mul_lt_top (by norm_num) hmin
  have hpos (a e : ℤ × ℤ) (paths : Fin 4 → grid.Walk 0 e)
      (hlen : ∀ i, (paths i).length ≤ 9)
      (hdisj : ∀ i j, i ≠ j → Disjoint (Shape.walkEdgeSet (paths i)) (Shape.walkEdgeSet (paths j))) :
      ∃ ℓ : Config → ℝ≥0, Measurable ℓ ∧ MemLp (fun ω => (ℓ ω : ℝ)) 2 P ∧
        (∫ ω, (ℓ ω : ℝ) ^ 2 ∂P) ≤ (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal ∧
        ∀ ω, ∃ path : grid.Walk a (a + e), path.length ≤ 9 ∧ walkCost ω path = ℓ ω := by
    let ℓ (ω : Config) := Shape.minCost4 paths (Shape.shift a ω)
    have hm : Measurable ℓ := (Shape.measurable_minCost4 paths).comp (Shape.shift a).measurable
    have hs : (∫⁻ ω, (ℓ ω : ℝ≥0∞) ^ 2 ∂P) ≤
        9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P := by
      rw [(Shape.measurePreserving_shift hPF a).lintegral_comp
        ((Shape.measurable_minCost4 paths).coe_nnreal_ennreal.pow_const 2)]
      exact Shape.lintegral_sq_minCost4_le hPF paths hdisj hlen
    refine ⟨ℓ, hm, memLp_two_of_lintegral_sq_lt_top hm (hs.trans_lt hK),
      integral_sq_le_of_lintegral hm hK.ne hs, fun ω => ?_⟩
    obtain ⟨i, hi⟩ := exists_minCost4_eq paths (Shape.shift a ω)
    have ha0 : Bridge.shiftIso a 0 = a := zero_add a
    have ha1 : Bridge.shiftIso a e = a + e := add_comm e a
    let p := (Bridge.walkEquivOfIso (Bridge.shiftIso a) 0 e (paths i)).copy ha0 ha1
    refine ⟨p, ?_, ?_⟩
    · dsimp only [p]
      rw [SimpleGraph.Walk.length_copy, Bridge.length_walkEquivOfIso]
      exact hlen i
    · dsimp only [p]
      rw [Glue.walkCost_copy, ← Bridge.walkCost_comp_edgeShift]
      simpa only [ℓ, Shape.shift_apply] using hi
  obtain ⟨a, b, horient, hdir⟩ := MetricGraph.normalize_edge huv
  have ha : ∃ ℓ : Config → ℝ≥0, Measurable ℓ ∧ MemLp (fun ω => (ℓ ω : ℝ)) 2 P ∧
      (∫ ω, (ℓ ω : ℝ) ^ 2 ∂P) ≤ (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal ∧
      ∀ ω, ∃ path : grid.Walk a b, path.length ≤ 9 ∧ walkCost ω path = ℓ ω := by
    rcases hdir with rfl | rfl
    · exact hpos a (1, 0) Shape.hBypass Shape.length_hBypass_le (fun _ _ => Shape.disjoint_hBypass)
    · exact hpos a (0, 1) Shape.vBypass Shape.length_vBypass_le (fun _ _ => Shape.disjoint_vBypass)
  rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · obtain ⟨ℓ, hm, hLp, hsq, hp⟩ := ha
    refine ⟨ℓ, hm, hLp, hsq, fun ω => ?_⟩
    obtain ⟨path, hlen, heq⟩ := hp ω
    exact ⟨path.reverse, by simpa only [SimpleGraph.Walk.length_reverse] using hlen,
      (R413.walkCost_reverse ω path).trans heq⟩

end AhlbergHoffman.Strict.Roads
