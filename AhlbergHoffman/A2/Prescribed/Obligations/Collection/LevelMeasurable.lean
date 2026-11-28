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
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurableAux

/-!
# The level events `J_h` and feasibility events are Borel
Part III, Section 2 (lem:collection: "These events are Borel by enumeration of finite paths and targets").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **The level events `J_h` and feasibility events are Borel** (Part III, Section 2). Fix a
countably based filter `F` of terminals, a finite list `L` of prescribed initial paths `x.2` from `x.1` to the common
last site `a`, a site `v` and `δ`. The event `J_h` that some finite path `W` from `a` continues each prescribed path
for cofinally many common terminals `z`, with deleted distance `T^{∖E(W)}(v, z) ≥ T(a, z) + hδ`, is Borel; so is the
event that the prescribed paths are feasible (occur together on cofinally many terminals). -/
theorem measurableSet_level (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (δ : ℝ) (a : ℤ × ℤ)
    (L : List (Σ u : ℤ × ℤ, grid.Walk u a)) (v : ℤ × ℤ) (J : ℤ → Set Config)
    (hJ : ∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
      (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z}) (h : ℤ) :
    MeasurableSet (J h) ∧ MeasurableSet {ω : Config | ∃ᶠ z in F, ∀ x ∈ L,
      ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ x.2.length < p.length ∧
        ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l} := by
  refine ⟨?_, ?_⟩
  · rw [hJ h, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun a' => ?_
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun W => ?_
    refine levelMeas_frequently hT fun z => ?_
    exact (levelMeas_measurableSet_forall_geodesic L (fun x => x.1) z
      (fun x p => (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l)).inter
      (levelMeas_measurableSet_deleted_le δ h {f | f ∈ W.edges} a v z)
  · exact levelMeas_frequently hT fun z =>
      levelMeas_measurableSet_forall_geodesic L (fun x => x.1) z
        (fun x p => x.2.length < p.length ∧ ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l)

end AhlbergHoffman.A2.Prescribed
