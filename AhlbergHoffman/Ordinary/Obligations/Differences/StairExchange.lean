/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairSides
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExchangeAuxGeometry

/-!
# The exchange inequality (7.1)

Source: Part I, Section 7 ((7.1): D(a,c) + D(b,h) ≥ D(a,h) + D(b,c) on a side of the staircase).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The exchange inequality (7.1)** (Part I, Section 7). For a configuration `ω`, a closed side `H` of the staircase
of `q = (a, b)` and indices `i ≤ j ≤ k ≤ l` of the staircase, the internal passage times satisfy
`D(w_i, w_l) + D(w_j, w_k) ≤ D(w_i, w_k) + D(w_j, w_l)`. -/
theorem passageTimeIn_stair_exchange (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) {i j k l : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    passageTimeIn ω H (stairVertex a b i) (stairVertex a b l) +
        passageTimeIn ω H (stairVertex a b j) (stairVertex a b k) ≤
      passageTimeIn ω H (stairVertex a b i) (stairVertex a b k) +
        passageTimeIn ω H (stairVertex a b j) (stairVertex a b l) := by
  obtain ⟨hline, hcol, hchord, hup, hlow⟩ := stairVertex_isLine_and_sides a b hb
  rcases hH with rfl | rfl
  · rw [hup]
    exact passageTimeIn_left_exchange ω hline hcol hchord hij hjk hkl
  · rw [hlow]
    exact passageTimeIn_right_exchange ω hline hcol hchord hij hjk hkl

end AhlbergHoffman.Ordinary
