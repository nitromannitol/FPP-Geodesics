/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingTrimAuxGeometry

/-!
# The wide and the narrow crossing events coincide

Source: Part I, Section 4 and (L1) ("trim the path at its first visit to n and its last preceding visit to zero").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The wide and the narrow crossing events coincide** (Part I, Section 4 and (L1)). A path from column `0` to column `n`
in the wide window `-n ≤ x ≤ 2n`, `|r| ≤ 8s`, of cost below `m₀ n + K s` can be trimmed, at its first visit to column `n`
and its last preceding visit to column `0`, to a path in the narrow window `0 ≤ x ≤ n`: nonnegative weights keep the
cost bound. -/
theorem crossEvent_subset_crossingEvent (m₀ τ K : ℝ) (s n : ℕ) :
    R413.crossEvent m₀ τ K s n ⊆ crossingEvent m₀ τ K s n := by
  rintro ω ⟨z, l, hz, h0, hl, hw, hc⟩
  obtain ⟨S, T, hST, hTl, hS, hT, hbox⟩ := CrossingTrimAux.exists_trim hz h0 hl
  refine ⟨fun k => z (S + k), T - S, fun k hk => hz (S + k) (by omega), by simpa using hS,
    by simpa [Nat.add_sub_cancel' hST] using hT, fun k hk => ?_, ?_⟩
  · obtain ⟨hx0, hxn⟩ := hbox (S + k) (by omega) (by omega)
    obtain ⟨-, -, hr⟩ := hw (S + k) (by omega)
    exact ⟨hx0, hxn, hr⟩
  · rw [CrossingTrimAux.segCost_shift, Nat.add_sub_cancel' hST]
    exact lt_of_le_of_lt (R413.segCost_mono (Nat.zero_le S) hTl) hc

end AhlbergHoffman.Ordinary
