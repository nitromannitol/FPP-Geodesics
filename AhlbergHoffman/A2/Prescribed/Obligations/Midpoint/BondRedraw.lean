/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.CondDistrib
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.BondRedrawAux

/-!
# One redrawn bond has absolutely continuous output
Part III, Section 4.4 (eq:excess-diverges: conditional output of one bond is dominated by (1 + 1/delta) times the conditional law).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **One redrawn bond has absolutely continuous output** (Part III, Section 4.4). For an edge `e` and `δ > 0`
with `P(ω_e < t - δ | other edges) > δ` almost surely, there is a Markov kernel on configurations which keeps all other
weights, never increases `ω_e`, lowers `ω_e` below `t - δ` when `ω_e > t` (redrawing from the conditional law restricted and
normalised to `[0, t - δ)`), and maps every input measure dominated by `C P` to an output measure dominated by `C (1 + δ⁻¹) P`. -/
theorem exists_bondRedraw_kernel (P : Measure Config) [IsProbabilityMeasure P] (e : Edge) (t δ : ℝ)
    (hδ : 0 < δ)
    (hlow : ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) :
    ∃ κ : ProbabilityTheory.Kernel Config Config, ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ω, ∀ᵐ ω' ∂(κ ω), (∀ f : Edge, f ≠ e → ω' f = ω f) ∧ ω' e ≤ ω e ∧
        (t < (ω e : ℝ) → (ω' e : ℝ) < t - δ)) ∧
      ∀ (C : ℝ≥0∞), C ≠ ⊤ → ∀ ν : Measure Config, ν ≤ C • P →
        ν.bind κ ≤ (C * ENNReal.ofReal (1 + δ⁻¹)) • P := by
  exact sweepAc_exists_kernel P e t δ hδ hlow

end AhlbergHoffman.A2.Prescribed
