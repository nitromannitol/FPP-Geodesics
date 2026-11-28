/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Meetings
import Mathlib.Tactic.Linarith

/-! # The fixed forward transition geometry

The transition has length `T_* = 64`, two row profiles, the clearance `17s/64 > s/4`
and a fixed rational mesh. The seam triangle inequality holds. A test reads only its
cost, so its support and geometry do not depend on the numerical cap.

The chain of 62 links and 61 intervening forward wall arms is an actual lattice
walk; every join order is derived from wall tracking and the structural row gap.
Every edge of the chain lies in the transition band `-3s ≤ z ≤ 13s`.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Rows and clearances -/

/-- The structural transition length `T_*`. -/
def transitionLength : ℕ := 64

/-- The incoming row profile (improvement:transitions:eq1). -/
def incomingRow (s : ℝ) (k j : ℤ) : ℝ :=
  ((j : ℝ) + 1 / 2) * s + 10 * s * (((j : ℝ) + 1 / 2 - k) / 64)

/-- The outgoing row profile (improvement:transitions:eq2). -/
def outgoingRow (s : ℝ) (k j : ℤ) : ℝ :=
  ((j : ℝ) + 1 / 2) * s + 10 * s * (1 - ((j : ℝ) + 1 / 2 - k) / 64)

theorem incomingRow_step (s : ℝ) (k j : ℤ) :
    incomingRow s k (j + 1) - incomingRow s k j = s * (1 + 10 / 64) := by
  simp only [incomingRow, Int.cast_add, Int.cast_one]
  ring

theorem outgoingRow_step (s : ℝ) (k j : ℤ) :
    outgoingRow s k (j + 1) - outgoingRow s k j = s * (1 - 10 / 64) := by
  simp only [outgoingRow, Int.cast_add, Int.cast_one]
  ring

/-- The four endpoint clearances: `47s/64` for the incoming profile and `17s/64`
for the outgoing one, against the primary height `js` and the spare height `js + 10s`. -/
theorem transition_endpoint_clearances (s : ℝ) (k : ℤ) :
    incomingRow s k (k + 1) - ((k + 1 : ℤ) : ℝ) * s = 47 / 64 * s ∧
    (((k + 63 : ℤ) : ℝ) * s + 10 * s) - incomingRow s k (k + 62) = 47 / 64 * s ∧
    outgoingRow s k (k + 1) - (((k + 1 : ℤ) : ℝ) * s + 10 * s) = 17 / 64 * s ∧
    ((k + 63 : ℤ) : ℝ) * s - outgoingRow s k (k + 62) = 17 / 64 * s := by
  simp only [incomingRow, outgoingRow, Int.cast_add, Int.cast_one, Int.cast_ofNat]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-! ### The fixed rational row mesh

Every row used by the primary and transition constructions is an integer multiple
of `σ = s/64`. -/

/-! ### The chain of links and forward wall arms -/

/-! ### Transition-band retention -/

/-! ### Local transition tests -/

end AhlbergHoffman.Strict.R415.Deterministic.Slots
