/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
import Mathlib.Tactic

/-! # Spatial-only kernels and the conditioning lemma

The product-integral version of the access charge integrates the unobserved spatial
coordinates against their product law, keeping the phases.

On a product probability space `Π i, X i` with law `infinitePi μ`, the kernel
`spatialKernel Q A f x = ∫⁻ y, f (merge A x y) dQ(y)` keeps the coordinates in `A`
and integrates the others. It needs no regular conditional distribution. If `f`
depends only on the coordinates in `M`, the kernel at `A` equals the kernel at any
`B` with `A ∩ M = B ∩ M`. Hence for `f` supported on a finite set `N` together with
an always-kept set `Φ` (the phases), the envelope `W = ∑_{B ⊆ N} K_{B∪Φ} f`
dominates `K_{A∪Φ} f` POINTWISE for every observation `A` at once, and
`E W ≤ 2^{|N|} E f`. Values `⊤` of a kernel are truncated termwise to `0`, so the
domination holds at every sample.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-! ### Observations by whole input cells -/

section Cells

variable {ι κ : Type*} {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- The conditioning envelope over subsets of a finite set `N` of input CELLS, the
coordinates being grouped by `cellOf` (`W_c = ∑_{I ⊆ N(c)} E[U_c | F_I]`). -/
def cellEnvelope (Q : Measure ((i : ι) → X i)) (cellOf : ι → κ) (Φ : Set ι) (N : Finset κ)
    (f : ((i : ι) → X i) → ℝ≥0∞) (x : (i : ι) → X i) : ℝ≥0 :=
  ∑ B ∈ N.powerset, (spatialKernel Q (cellOf ⁻¹' ↑B ∪ Φ) f x).toNNReal

theorem measurable_cellEnvelope (Q : Measure ((i : ι) → X i)) [SFinite Q] (cellOf : ι → κ)
    (Φ : Set ι) (N : Finset κ) {f : ((i : ι) → X i) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (cellEnvelope Q cellOf Φ N f) := by
  unfold cellEnvelope
  exact Finset.measurable_sum _ fun B _ => (measurable_spatialKernel Q _ hf).ennreal_toNNReal

end Cells

end AhlbergHoffman.Strict.R415.Recipes.Access
