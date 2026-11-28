/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourPositions
import Mathlib.Tactic

/-! # The entry and exit detours of every sparse site

See `Detours.lean` for the positions. Here the routes are
instantiated in the coordinates of the incoming (outgoing) road's relative family, and the halo
avoidance of every vertex is read off from `Far2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem siteVec_sparse_rel (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w w' : Site) :
    ((siteVec (sparseSite Sp v w')).1 : ℝ) = ((siteVec (sparseSite Sp v w)).1 : ℝ) +
        ((Sp : ℕ) : ℝ) * ((siteCoord w' 0 - siteCoord w 0 : ℤ) : ℝ) ∧
      ((siteVec (sparseSite Sp v w')).2 : ℝ) = ((siteVec (sparseSite Sp v w)).2 : ℝ) +
        ((Sp : ℕ) : ℝ) * ((siteCoord w' 1 - siteCoord w 1 : ℤ) : ℝ) := by
  rw [siteVec_sparseSite, siteVec_sparseSite]
  push_cast
  constructor <;> ring

theorem corridor_index (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1)) (fam : Fin 2) (k : ℤ) :
    ((RealizedAccess.corridorLabel Sp v fam k).index : ℝ) =
      (if fam = 0 then ((v 1 : ℕ) : ℝ) else ((v 0 : ℕ) : ℝ)) + ((Sp : ℕ) : ℝ) * k -
        100 * ((tR : ℝ) + 1) := by
  have hd : (((Sp : ℕ) : ℤ) / 2 : ℤ) = 100 * ((tR : ℤ) + 1) := by
    rw [hSp]
    push_cast
    omega
  have hd' : (((Sp : ℕ) / 2 : ℕ) : ℤ) = 100 * ((tR : ℤ) + 1) := by
    rw [hSp]
    push_cast
    omega
  unfold RealizedAccess.corridorLabel
  split_ifs with hf
  · simp only
    rw [hd]
    push_cast
    ring
  · simp only
    rw [hd]
    push_cast
    ring

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
