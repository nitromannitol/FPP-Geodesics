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
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.HeavyEdgesAuxGeometry

/-!
# Heavy edges

Source: Part I, Section 9 (Peierls bound (8√p)^n and Borel-Cantelli: long simple paths have more than half their edges heavy).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Heavy edges** (Part I, Section 9). If the weight law gives mass less than `1/64` to `[0, h]`, then almost surely,
from every root, every sufficiently long simple path has more than half of its edges of weight greater than `h`. -/
theorem ae_heavy_edges (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (h : ℝ≥0) (hh : F (Set.Iic h) < 1 / 64) :
    ∀ᵐ ω ∂P, ∀ a : ℤ × ℤ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ g : ℕ → ℤ × ℤ, g 0 = a → R413.IsLPath g n →
      R413.IsSimpleOn g n →
      n < 2 * ((Finset.range n).filter (fun i => h < ω (R413.toEdge (g i) (g (i + 1))))).card := by
  classical
  have hall : ∀ a : ℤ × ℤ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ω ∉ HeavyEdgesAux.heavyBad h a n :=
    fun a => HeavyEdgesAux.ae_eventually_heavy P F hPF h hh a
  filter_upwards [ae_all_iff.2 hall] with ω hω
  intro a
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω a)
  refine ⟨N, fun n hn g hga hpath hsimple => ?_⟩
  by_contra hbad
  have hc : 2 * ((Finset.range n).filter
      (fun i => h < ω (R413.toEdge (g i) (g (i + 1))))).card ≤ n := not_lt.1 hbad
  have hpath' : ∀ k < n, grid.Adj (g k) (g (k + 1)) := hpath
  subst a
  apply hN n hn
  refine ⟨g n, HeavyEdgesAux.walkOfSeq g n hpath',
    HeavyEdgesAux.isPath_walkOfSeq hpath' hsimple,
    HeavyEdgesAux.length_walkOfSeq g n hpath', ?_⟩
  rw [HeavyEdgesAux.heavyCount_walkOfSeq]
  exact hc

end AhlbergHoffman.Ordinary
