/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.IntegratedAssembly
public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeSparse
import Mathlib.Tactic

/-! # Integrated selected tails on a full-rank lattice

The level-count bound in the
assembly lemma is discharged by the proved sparse theorem, for every law.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

theorem measurable_threshold_map (t : ℝ) : Measurable (fun u : ℝ≥0 => decide (t < (u : ℝ))) := by
  apply measurable_to_bool
  simpa only [Set.preimage, mem_singleton_iff, decide_eq_true_eq] using
    (measurableSet_lt measurable_const measurable_coe_nnreal_real : MeasurableSet {u : ℝ≥0 | t < (u : ℝ)})

end AhlbergHoffman.Strict.R415.P4
