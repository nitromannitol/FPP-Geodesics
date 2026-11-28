/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ConnectionCostAuxBounds

/-!
# The cost of the connecting routes

Source: Part I, Section 5 (the ten raw costs sum to at most w with probability 1 - o(1); the detour costs have expectation at most 36 w E U; Markov).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The cost of the connecting routes** (Part I, Section 5). Under the broader law, for every `q > 0` there are `C'` and
`w₀` such that, for all `w ≥ w₀`, any ten edges and any lists of at most `36 w` bypass base sites, with probability at
least `1 - q/2` the ten raw weights add up to at most `w` and the cheapest bypass costs of the sites add up to at most
`C' w`. -/
theorem exists_measure_connection_cost_gt_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (q : ℝ≥0∞) (hq : 0 < q) :
    ∃ (C' : ℝ) (w₀ : ℕ), 0 ≤ C' ∧ ∀ w : ℕ, w₀ ≤ w → ∀ (Eraw : Finset Edge) (Sh Sv : List (ℤ × ℤ)),
      Eraw.card ≤ 10 → Sh.length + Sv.length ≤ 36 * w →
      P ({ω : Config | (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)} ∪
        {ω : Config | C' * w < (Sh.map fun y => (Shape.hCost ω y : ℝ)).sum +
          (Sv.map fun y => (Shape.vCost ω y : ℝ)).sum}) ≤ q / 2 := by
  obtain ⟨F, hF, hiid, -, hmom⟩ := hP
  by_cases hqt : q = ⊤
  · refine ⟨0, 0, le_rfl, fun w _ Eraw Sh Sv _ _ => ?_⟩
    rw [hqt, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact le_top
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
  obtain ⟨M, hMh, hMv, hMtop⟩ : ∃ M : ℝ≥0∞,
      ∫⁻ ω, (Shape.minCost4 Shape.hBypass ω : ℝ≥0∞) ∂P ≤ M ∧
      ∫⁻ ω, (Shape.minCost4 Shape.vBypass ω : ℝ≥0∞) ∂P ≤ M ∧ M ≠ ⊤ :=
    ⟨max (∫⁻ ω, (Shape.minCost4 Shape.hBypass ω : ℝ≥0∞) ∂P)
        (∫⁻ ω, (Shape.minCost4 Shape.vBypass ω : ℝ≥0∞) ∂P),
      le_max_left _ _, le_max_right _ _,
      (max_lt (Shape.lintegral_minCost4_hBypass_lt_top hiid hmom)
        (Shape.lintegral_minCost4_vBypass_lt_top hiid hmom)).ne⟩
  have hMeq : M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hMtop).symm
  have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hk : 0 < q.toReal / 4 := by positivity
  obtain ⟨n, hn⟩ := ConnectionCostAux.exists_nat_measure_Ioi_le F
    (ε := ENNReal.ofReal (q.toReal / 4 / 10)) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨36 * M.toReal / (q.toReal / 4) + 1, 10 * n + 1, by positivity, fun w hw Eraw Sh Sv hE hlen => ?_⟩
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hA : P {ω : Config | (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)} ≤ ENNReal.ofReal (q.toReal / 4) := by
    refine (ConnectionCostAux.measure_raw_le hiid w Eraw hE).trans ?_
    have hnw : (n : ℝ≥0) ≤ (w : ℝ≥0) / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : n * 10 ≤ w)
    calc (10 : ℝ≥0∞) * F (Ioi ((w : ℝ≥0) / 10)) ≤ 10 * ENNReal.ofReal (q.toReal / 4 / 10) :=
          by gcongr; exact hn _ hnw
      _ = ENNReal.ofReal (q.toReal / 4) := by
          rw [← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hc : 0 < (36 * M.toReal / (q.toReal / 4) + 1) * w := by positivity
  have hB := ConnectionCostAux.measure_detour_le hiid M (ENNReal.ofReal (q.toReal / 4)) hMh hMv Sh Sv
    ((36 * M.toReal / (q.toReal / 4) + 1) * w) hc (by
      calc ((Sh.length + Sv.length : ℕ) : ℝ≥0∞) * M ≤ ((36 * w : ℕ) : ℝ≥0∞) * M :=
            by gcongr
        _ = ENNReal.ofReal (36 * w * M.toReal) := by
            rw [hMeq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.toReal_ofReal hm]
            push_cast
            rfl
        _ ≤ ENNReal.ofReal ((36 * M.toReal / (q.toReal / 4) + 1) * w) * ENNReal.ofReal (q.toReal / 4) := by
            rw [← ENNReal.ofReal_mul hc.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have : (36 * M.toReal / (q.toReal / 4) + 1) * w * (q.toReal / 4) =
                36 * M.toReal * w + q.toReal / 4 * w := by
              field_simp
            rw [this]
            nlinarith)
  calc P _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (q.toReal / 4) + ENNReal.ofReal (q.toReal / 4) := add_le_add hA hB
    _ = q / 2 := by
        rw [← ENNReal.ofReal_add hk.le hk.le, show q.toReal / 4 + q.toReal / 4 = q.toReal / 2 by ring,
          ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hqt, ENNReal.ofReal_ofNat]

end AhlbergHoffman.Ordinary
