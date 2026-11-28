/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.Master

/-! # Numerical data for the retained pieces

These data contain the finite
piece costs and normalized link lists. They do not assert existence of an
extraction for a road. The adapter from the concrete extraction is
separate; all its inequalities are explicit below.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset

namespace AhlbergHoffman.Strict.R415.P7

structure PieceData (k : ℕ) where
  regular : Set (Fin k)
  links : Fin k → List ℝ
  cost : Fin k → ℝ
  tunnel : Fin k → ℝ
  cutError : Fin k → ℝ

namespace PieceData

variable {k : ℕ}

def Valid (D : PieceData k) (q : ℕ) : Prop :=
  (∀ i, (D.links i).length ≤ q) ∧
  (∀ i, i ∈ D.regular → (D.links i).sum ≤ D.cost i) ∧
  (∀ i, -(D.tunnel i + D.cutError i) ≤ D.cost i) ∧
  (∀ i, 0 ≤ D.tunnel i) ∧ (∀ i, 0 ≤ D.cutError i)

def linkCount (D : PieceData k) : ℕ := ∑ i, (D.links i).length

def cappedSum (D : PieceData k) (J M : ℝ) : ℝ :=
  ∑ i, ((D.links i).map (clip J M)).sum

def totalCost (D : PieceData k) : ℝ := ∑ i, D.cost i

def loss (D : PieceData k) (J M T : ℝ) (q : ℕ) : ℝ :=
  ((q : ℝ)*M+2*T)*(exceptionalPieces D.regular D.links J).card +
    ∑ i, (tailCharge T (D.tunnel i)+tailCharge T (D.cutError i))

theorem cappedSum_le_cost_add_loss (D : PieceData k) {q : ℕ} (hD : D.Valid q)
    {J M T : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    D.cappedSum J M ≤ D.totalCost + D.loss J M T q := by
  have h := capped_master_comparison D.regular D.links D.cost D.tunnel D.cutError
    hJ hM hT q hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2
  change _ ≤ _ at h
  dsimp [cappedSum, totalCost, loss]
  linarith only [h]

end PieceData
end AhlbergHoffman.Strict.R415.P7
