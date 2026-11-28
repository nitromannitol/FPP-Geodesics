/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedCost
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # A saving on retained occurrences saves the original competitor

Nonnegative coordinatewise lowering
lets a loop-erased subpath's saving pass to the old full route. The output
law's calibration is not an input.
-/

@[expose] public noncomputable section

open SimpleGraph List

namespace AhlbergHoffman.Strict.Roads

theorem walkCost_sub_eq_sum (ω ω' : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    (walkCost ω path : ℝ) - (walkCost ω' path : ℝ) =
      (path.darts.map (fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ) - (ω' ⟨d.edge, d.edge_mem⟩ : ℝ))).sum := by
  simp only [walkCost, NNReal.coe_list_sum, List.map_map, Function.comp_def]
  induction path.darts with
  | nil => simp only [List.map_nil, List.sum_nil, sub_self]
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

theorem walkCost_saving_mono_of_darts_sublist (ω ω' : Config)
    (hω : ∀ e, ω' e ≤ ω e) {u v x y : ℤ × ℤ} (path : grid.Walk u v) (part : grid.Walk x y)
    (hpart : part.darts <+ path.darts) :
    (walkCost ω part : ℝ) - (walkCost ω' part : ℝ) ≤
      (walkCost ω path : ℝ) - (walkCost ω' path : ℝ) := by
  rw [walkCost_sub_eq_sum, walkCost_sub_eq_sum]
  apply (hpart.map (fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ) - (ω' ⟨d.edge, d.edge_mem⟩ : ℝ))).sum_le_sum
  intro t ht
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
  exact sub_nonneg.2 (by exact_mod_cast hω ⟨d.edge, d.edge_mem⟩)

theorem walkCost_saving_of_darts_sublist (ω ω' : Config)
    (hω : ∀ e, ω' e ≤ ω e) {u v x y : ℤ × ℤ} (path : grid.Walk u v) (part : grid.Walk x y)
    (hpart : part.darts <+ path.darts) {saving : ℝ}
    (hsave : (walkCost ω' part : ℝ) ≤ (walkCost ω part : ℝ) - saving) :
    (walkCost ω' path : ℝ) ≤ (walkCost ω path : ℝ) - saving := by
  have hh := walkCost_saving_mono_of_darts_sublist ω ω' hω path part hpart
  linarith only [hh, hsave]

end AhlbergHoffman.Strict.Roads
