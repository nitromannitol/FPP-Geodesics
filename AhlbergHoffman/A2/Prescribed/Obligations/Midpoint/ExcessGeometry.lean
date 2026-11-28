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
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessGeometryAux

/-!
# Geometry of the sweep
Part III, Section 4.4 ("If D_w(x,z) <= M, the old route through w now has cost strictly below the old T(x,z). Every new minimizing path must visit D").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Geometry of the sweep** (Part III, Section 4.4). Let `S` be the sites of the box `c + K_{2n}`, `c = w - n e₁`, and `D` its
bonds. Let `ω` be a metric configuration whose geodesics from the inner to the outer boundary of the box have more than `γ`
times their length bonds of weight `> t`, and let `ω'` agree with `ω` outside `D`, not exceed it on `D`, and lower every bond
of `D` of weight `> t` below `t - δ`. If `z ∉ S`, `M ≤ γ n δ` and the additive excess `T(x, w) + T(w, z) - T(x, z)` of `ω` is at
most `M`, then every geodesic from `x` to `z` for `ω'` visits `S`. -/
theorem visits_box_of_sweep_excess_le (ω ω' : Config) (hω : IsMetricConfig ω) (t δ γ M : ℝ)
    (hδ : 0 < δ) (w : ℤ × ℤ) (n : ℕ) (hn : M ≤ γ * n * δ) (c : ℤ × ℤ)
    (hc : c = w - ((n : ℤ), 0)) (S : Finset (ℤ × ℤ))
    (hS : ∀ v : ℤ × ℤ, v ∈ S ↔ max |(v - c).1| |(v - c).2| ≤ 2 * n) (D : Finset Edge)
    (hD : ∀ f : Edge, f ∈ D ↔ ∀ v ∈ (f : Sym2 (ℤ × ℤ)), v ∈ S)
    (hheavy : ∀ x y : ℤ × ℤ, max |(x - c).1| |(x - c).2| = n → max |(y - c).1| |(y - c).2| = 2 * n →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    (hout : ∀ f : Edge, f ∉ D → ω' f = ω f) (hdec : ∀ f ∈ D, ω' f ≤ ω f)
    (hlow : ∀ f ∈ D, t < (ω f : ℝ) → (ω' f : ℝ) < t - δ) (x z : ℤ × ℤ) (hz : z ∉ S)
    (hexc : (passageTime ω x w : ℝ) + passageTime ω w z - passageTime ω x z ≤ M) :
    ∀ p : grid.Walk x z, IsGeodesic ω' p → ∃ v ∈ S, v ∈ p.support := by
  intro p hp
  by_contra hno
  have hno' : ∀ v ∈ S, v ∉ p.support := fun v hv hvp => hno ⟨v, hv, hvp⟩
  obtain ⟨r, hr⟩ := excessGeometry_route_cost ω ω' hω t δ γ M hδ w n hn c hc S hS D hD hheavy hout
    hdec hlow x z hz hexc
  have h1 : walkCost ω' p = walkCost ω p := excessGeometry_avoid_cost ω ω' S D hD hout p hno'
  have h2 : passageTime ω x z ≤ walkCost ω p := Glue.passageTime_le ω p
  have h3 : passageTime ω' x z ≤ walkCost ω' r := Glue.passageTime_le ω' r
  have h4 : walkCost ω' p = passageTime ω' x z := hp
  have h5 : (passageTime ω x z : ℝ) ≤ walkCost ω' p := by
    rw [h1]; exact_mod_cast h2
  have h6 : (passageTime ω' x z : ℝ) ≤ walkCost ω' r := by exact_mod_cast h3
  have h7 : (walkCost ω' p : ℝ) = passageTime ω' x z := by exact_mod_cast h4
  linarith

end AhlbergHoffman.A2.Prescribed
