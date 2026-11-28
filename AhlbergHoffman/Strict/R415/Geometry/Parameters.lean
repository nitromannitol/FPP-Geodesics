/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.MI
import AhlbergHoffman.Strict.MI.Rate.Optimization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Extraction exponents

Choose `L`, put `N = n^L`, and take `m_* > 4` with `m_* ϑ > 2L + 10`.
The exponent `chi p` is the existing `Strict.Interfaces.MI` exponent. Deterministic real
arithmetic; no measure appears in any statement.
-/

@[expose] public noncomputable section

open Filter Topology

namespace AhlbergHoffman.Strict.R415.Geometry

def extractionChi (p : ℝ) : ℝ := (1 + chi p) / 2

theorem extractionChi_bounds {p : ℝ} (hp : 1 < p) :
    0 < extractionChi p ∧ chi p < extractionChi p ∧ extractionChi p < 1 := by
  have h0 := Rate.chi_pos hp
  have h1 := Rate.chi_lt_one hp
  dsimp [extractionChi]
  constructor
  · linarith only [h0]
  constructor <;> linarith only [h1]

end AhlbergHoffman.Strict.R415.Geometry
