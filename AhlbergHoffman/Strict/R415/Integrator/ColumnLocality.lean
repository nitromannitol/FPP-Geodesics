/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Locality
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallLabels
public import AhlbergHoffman.Strict.R415.P4.Probability.Supports

/-! # Entire marked-gauge columns use disjoint primitive strips

All rows of one canonical marked
gauge column use one strip, including the distant reference's phase.
This does not assert locality or independence of full link rows.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Gauges

open AhlbergHoffman.Strict.R415.Integrator
open Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def columnSupport (I : Run P p S) (w : WorldKey) (j : ℤ) (D : ℕ) : Set I.Coord :=
  {i | |(cell I w ⟨0, I.plan.phaseSize.pos⟩ i).1 - j| ≤ D}

theorem cell_phaseKey_wallCopy (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    (cell I (worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩
      (Access.phaseCoord I (phaseKey I (wallCopy I (worldKey kind o 0) j)))).1 = j := by
  change ⌊(meshPoint I (worldKey kind o 0)
    (toPlane (copyOrigin I (wallCopy I (worldKey kind o 0) j)))).1⌋ = j
  have he : copyOrigin I (wallCopy I (worldKey kind o 0) j) =
      nominalOrigin I (wallCopy I (worldKey kind o 0) j) := by
    rw [copyOrigin_wallCopy, nominalOrigin_wallCopy]
  rw [he, meshPoint_wallOrigin]
  exact Int.floor_intCast j

theorem columnSupport_disjoint (I : Run P p S) (w : WorldKey) (D : ℕ) (j k : ℤ)
    (hjk : 2 * (D : ℤ) < |j-k|) : Disjoint (columnSupport I w j D) (columnSupport I w k D) := by
  apply Set.disjoint_left.mpr
  intro i hi hk
  change |(cell I w ⟨0,I.plan.phaseSize.pos⟩ i).1 - j| ≤ D at hi
  change |(cell I w ⟨0,I.plan.phaseSize.pos⟩ i).1 - k| ≤ D at hk
  have h := abs_sub_le j (cell I w ⟨0,I.plan.phaseSize.pos⟩ i).1 k
  have hi' : |j - (cell I w ⟨0,I.plan.phaseSize.pos⟩ i).1| ≤ D := by
    simpa only [abs_sub_comm] using hi
  exact (not_le_of_gt hjk) (h.trans (by linarith only [hi',hk]))

end AhlbergHoffman.Strict.R415.Recipes.Gauges
