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
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.PrefixShiftAux

/-!
# Feasible prefixes at a site correspond to feasible prefixes at the origin
Part III, Section 2 (D_x(U): every prefix occurring cofinally at x is a feasible prefix; translation of the filter).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Feasible prefixes at a site correspond to feasible prefixes at the origin** (Part III, Section 2).
If a path `g` is a prefix limit at `x` of geodesics to terminals tending to a translation invariant filter `F`, then for every
depth `m` there is a finite path `c` from the origin with the same first `m` steps (translated by `x`) which is a feasible prefix
at the origin for the shifted weights `θ_x ω`. -/
theorem exists_shifted_prefix (ω : Config) (F : Filter (ℤ × ℤ))
    (hFshift : ∀ w : ℤ × ℤ, Filter.map (fun z : ℤ × ℤ => z + w) F = F) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (hg : ∀ m : ℕ, ∃ᶠ z in F, ∃ p : grid.Walk x z, IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = g l) (m : ℕ) :
    ∃ c : Σ a : ℤ × ℤ, grid.Walk 0 a, c.2.length = m ∧ (∀ l ≤ m, x + c.2.getVert l = g l) ∧
      ∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic (latticeShift x ω) p ∧ c.2.length < p.length ∧
        ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l := by
  obtain ⟨z0, p0, -, hlen0, hpre0⟩ := (hg m).exists
  obtain ⟨q, hqlen, hqv, -⟩ := prefixShift_exists_walk x (u := 0) (v := p0.getVert m - x)
    (zero_add x) (sub_add_cancel _ _) (p0.take m)
  have hqm : q.length = m := by
    rw [hqlen, SimpleGraph.Walk.take_length]
    exact inf_eq_left.2 hlen0.le
  have hqg : ∀ l ≤ m, x + q.getVert l = g l := by
    intro l hl
    rw [add_comm, hqv l, SimpleGraph.Walk.take_getVert, inf_eq_right.2 hl]
    exact hpre0 l hl
  refine ⟨⟨_, q⟩, hqm, hqg, ?_⟩
  have key : ∃ᶠ z' in Filter.map (fun z : ℤ × ℤ => z + -x) F, ∃ p : grid.Walk 0 z',
      IsGeodesic (latticeShift x ω) p ∧ q.length < p.length ∧
        ∀ l ≤ q.length, p.getVert l = q.getVert l := by
    rw [Filter.frequently_map]
    refine (hg m).mono ?_
    rintro z ⟨p, hp, hlt, hpre⟩
    obtain ⟨q', hq'len, hq'v, hiff⟩ := prefixShift_exists_walk x (u := 0) (v := z + -x)
      (zero_add x) (neg_add_cancel_right z x) p
    refine ⟨q', (hiff ω).1 hp, ?_, ?_⟩
    · rw [hq'len, hqm]
      exact hlt
    · intro l hl
      rw [hqm] at hl
      apply add_right_cancel (b := x)
      rw [hq'v l, hpre l hl, add_comm (q.getVert l) x, hqg l hl]
  rwa [hFshift] at key

end AhlbergHoffman.A2.Prescribed
