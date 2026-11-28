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
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessDiverges
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.MidpointSequenceAux

/-!
# Midpoint decay for deterministic sequences
Part III, Section 4.4 (eq:near-midpoint at M = 0, AH 2.1 for deterministic escaping sequences).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Midpoint decay for deterministic sequences** (Part III, Section 4.4, Ahlberg-Hoffman 2.1). If `x_k, z_k` are
deterministic sequences of sites with both sup norms tending to infinity, the probability that the geodesic from `x_k` to `z_k`
visits the origin tends to `0`. -/
theorem tendsto_measure_geodesic_visits_origin (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x z : ℕ → ℤ × ℤ)
    (hx : Tendsto (fun k => max |(x k).1| |(x k).2|) atTop atTop)
    (hz : Tendsto (fun k => max |(z k).1| |(z k).2|) atTop atTop) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (x k) (z k), IsGeodesic ω p ∧
      (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hmem : ∀ k, unitDir (z (ns k)) ∈ Metric.closedBall (0 : Plane) 1 := fun k => by
    simpa using midpointSeq_norm_unitDir_le (z (ns k))
  obtain ⟨u, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Plane) 1).tendsto_subseq hmem
  have hψ : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hz' := hz.comp hψ
  have hu : ‖u‖ = 1 := by
    have hn : Tendsto (fun k => ‖unitDir (z (ns (φ k)))‖) atTop (𝓝 ‖u‖) := hlim.norm
    have h1 : ∀ᶠ k in atTop, ‖unitDir (z (ns (φ k)))‖ = 1 := by
      filter_upwards [hz'.eventually_ge_atTop 1] with k hk
      exact midpointSeq_norm_unitDir_eq_one (by exact_mod_cast hk)
    exact tendsto_nhds_unique hn (tendsto_const_nhds.congr' (h1.mono fun k hk => hk.symm))
  exact ⟨φ, midpointSeq_tendsto_of_unitDir P hP (fun k => x (ns (φ k))) (fun k => z (ns (φ k)))
    (hx.comp hψ) hz' u hu hlim⟩

end AhlbergHoffman.A2.Prescribed
