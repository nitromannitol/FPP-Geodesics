/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.SavingParameters
public import AhlbergHoffman.Strict.Roads.LowerTransfer

/-! # The eventual scale conditions for the positive road bound -/

@[expose] public noncomputable section

open Filter

namespace AhlbergHoffman.Strict.Roads

theorem exists_lower_scale {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (H C V c : ℝ) (hC : 0 ≤ C) (hV : 0 ≤ V) (hc : 0 < c) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → 2*H < (n : ℝ) ∧
      ‖g.frame.toContinuousLinearMap‖/(n : ℝ) ≤ (g.s : ℝ)/1000 ∧
      C*V*(n : ℝ)^2*Real.exp (-c*(crossingThreshold f.h n)) ≤ 1/8 := by
  let a := 1/(2*(‖f.h‖+1))
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_exceptional_bound_le C V c a hc ha)
  let r := (g.s : ℝ)/1000
  have hr : 0 < r := div_pos (road_s_bounds g).1 (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2*H) (‖g.frame.toContinuousLinearMap‖/r))
  let N : ℕ+ := ⟨max N₀ M + 1, by omega⟩
  refine ⟨N, ?_⟩
  intro n hnN
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hN : max N₀ M + 1 ≤ (n : ℕ) := hnN
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ (n : ℕ) by omega)
  refine ⟨((le_max_left _ _).trans_lt hM).trans_le hMn, ?_, ?_⟩
  · have hh := ((le_max_right _ _).trans_lt hM).trans_le hMn
    have hh' := (div_lt_iff₀ hr).mp hh
    apply (div_le_iff₀ hn).mpr
    change ‖g.frame.toContinuousLinearMap‖ ≤ r*(n : ℝ)
    linarith only [hh']
  · have hm : a*(n : ℝ) ≤ (crossingThreshold f.h n : ℝ) := by
      have hh := Nat.le_ceil ((n : ℝ)/(2*(‖f.h‖+1)))
      simpa only [a, crossingThreshold, one_div, div_eq_mul_inv, one_mul, mul_comm] using hh
    apply le_trans ?_ (hN₀ (n : ℕ) (by omega))
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity : 0 ≤ C*V*(n : ℝ)^2)
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hm hc.le)

end AhlbergHoffman.Strict.Roads
