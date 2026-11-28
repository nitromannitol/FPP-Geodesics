/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Combination
public import AhlbergHoffman.Strict.Statements.Roads.FlatFace
public import Mathlib.Topology.Order.Compact
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import AhlbergHoffman.Infra.Convex.Basic
import Mathlib.Tactic

/-! # Contact cones, fine increments and bad-piece penalties

The fine-increment lemmas are measure-free and are
stated for finite index sets.

Compact annuli outside a neighbourhood of the contact cone have a strictly
positive deficit. The backward penalty uses only `μ ≥ |h|` and the metric lower
bounds, supplied as plain inequalities. No strict convexity, smoothness or
exposed-point hypothesis is used, and no measure appears.
-/

@[expose] public noncomputable section

open Set Finset
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Geometry

/-- Count the bad full fine increments, paying at most one incomplete
terminal increment: the bad indices `T` number at most their norm mass divided by the
full-step length `r`, plus one. -/
theorem bad_fine_increment_count {ι : Type*} (μ : PlaneNorm) (z : ι → Plane)
    (s T full : Finset ι) (hTs : T ⊆ s) (hincomplete : (s \ full).card ≤ 1) {r : ℝ}
    (hr : 0 < r) (hlength : ∀ i ∈ full, r ≤ μ.1 (z i)) :
    (T.card : ℝ) ≤ (∑ i ∈ T, μ.1 (z i)) / r + 1 := by
  classical
  have hmass : r * ((T ∩ full).card : ℝ) ≤ ∑ i ∈ T, μ.1 (z i) := by
    calc
      _ = ∑ _i ∈ T ∩ full, r := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ T ∩ full, μ.1 (z i) := sum_le_sum (fun i hi => hlength i (mem_inter.1 hi).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left
          (fun i _ _ => apply_nonneg μ.1 (z i))
  have hcard := card_sdiff_add_card_inter T full
  have hrest : (T \ full).card ≤ 1 :=
    (Finset.card_le_card (sdiff_subset_sdiff hTs (Subset.refl full))).trans hincomplete
  have hcard' : (T.card : ℝ) ≤ ((T ∩ full).card : ℝ) + 1 := by
    exact_mod_cast (by omega : T.card ≤ (T ∩ full).card + 1)
  have hdiv : ((T ∩ full).card : ℝ) ≤ (∑ i ∈ T, μ.1 (z i)) / r :=
    (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hmass)
  exact hcard'.trans (add_le_add hdiv le_rfl)

end AhlbergHoffman.Strict.R415.Geometry
