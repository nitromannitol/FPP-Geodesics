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
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.FiniteSweepAux

/-!
# The finite bond sweep
Part III, Section 4.4 (eq:excess-diverges: "process every internal bond once in a fixed order ... the finite sweep has absolutely continuous output ... Each old high bond in D loses more than delta").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **The finite bond sweep** (Part III, Section 4.4). For a finite set `D` of bonds there is a Markov kernel
on configurations (process each bond of `D` once, in a fixed order, by the one-bond kernel) which leaves all bonds outside `D`
unchanged, never increases a bond of `D`, lowers every bond of `D` of weight `> t` below `t - δ`, and whose output law
from the input law `P` is dominated by `(1 + δ⁻¹)^{|D|} P`. -/
theorem exists_finite_sweep (P : Measure Config) [IsProbabilityMeasure P] (t δ : ℝ) (hδ : 0 < δ)
    (hlow : ∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω)
    (D : Finset Edge) :
    ∃ κ : ProbabilityTheory.Kernel Config Config, ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ω, ∀ᵐ ω' ∂(κ ω), (∀ f : Edge, f ∉ D → ω' f = ω f) ∧ (∀ f ∈ D, ω' f ≤ ω f) ∧
        ∀ f ∈ D, t < (ω f : ℝ) → (ω' f : ℝ) < t - δ) ∧
      P.bind κ ≤ ENNReal.ofReal ((1 + δ⁻¹) ^ D.card) • P := by
  obtain ⟨κ, hκ, hpath, hmeas⟩ := finiteSweepAux_exists P t δ hδ hlow D
  refine ⟨κ, hκ, hpath, ?_⟩
  have h := hmeas 1 ENNReal.one_ne_top P (by rw [one_smul])
  rwa [one_mul] at h

end AhlbergHoffman.A2.Prescribed
