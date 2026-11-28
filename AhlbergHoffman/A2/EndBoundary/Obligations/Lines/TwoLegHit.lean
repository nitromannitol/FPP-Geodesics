/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.TwoLegHitAux

/-!
# The geodesic to a far point of an arm passes through the end of a far block
Part IV, Section 2.1 (the paragraph after lem:oneblock: "choose k > 2T(o,y) so far that G(o,y) misses the interval ... the walk o -> y -> q_j has excess at most 2T(o,y) < k ... its second leg must hit it ... passes through the same q^sigma_m").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The geodesic to a far point of an arm passes through the end of a far block** (Part IV, Section 2.1). On a metric configuration let `q` be an injective bigeodesic with the block bound `k` on
`q^σ[k, m]`, and let `y` be a site with `2 T(q_0, y) < k` such that `Geo(q_0, y)` misses the arm beyond `k`. Then for
every `j > m` the geodesic from `y` to `q^σ_j` is the geodesic from `y` to `q^σ_m` followed by the arm from `q^σ_m` to
`q^σ_j`. -/
theorem geodesic_through_block_end (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (_hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (k m : ℕ) (hkm : k ≤ m)
    (hblock : BlockTest ω q hq (if σ = 1 then (k : ℤ) else -(m : ℤ)) (if σ = 1 then (m : ℤ) else -(k : ℤ))
      (k : ℝ))
    (y : ℤ × ℤ) (hy : 2 * (passageTime ω (q 0) y : ℝ) < k)
    (hmiss : ∀ i : ℕ, k ≤ i → q (σ * (i : ℤ)) ∉ geoSet ω (q 0) y) (j : ℕ) (hj : m < j) :
    ∃ (p₁ : grid.Walk y (q (σ * (m : ℤ)))) (p₂ : grid.Walk (q (σ * (m : ℤ))) (q (σ * (j : ℤ)))),
      IsGeodesic ω p₁ ∧ p₂.length = j - m ∧
        (∀ i : ℕ, i ≤ j - m → p₂.getVert i = q (σ * ((m : ℤ) + (i : ℤ)))) ∧ IsGeodesic ω (p₁.append p₂) := by
  classical
  obtain ⟨G₁, hG₁, -⟩ := hω.2.2 (q 0) y
  obtain ⟨G₂, hG₂, -⟩ := hω.2.2 y (q (σ * (j : ℤ)))
  obtain ⟨i, hki, him, hi⟩ :=
    twoLegHit_hits ω q hq hbi σ hσ k m hkm hblock y hy G₁ hG₁ hmiss j hj G₂ hG₂
  have hsplit := escapeHit_geodesic_split ω G₂ hG₂ hi
  have hcol := twoLegHit_line_between ω q hq hbi (x := σ * (i : ℤ)) (y := σ * (m : ℤ))
    (z := σ * (j : ℤ)) (by rcases hσ with rfl | rfl
                           · left; constructor <;> omega
                           · right; constructor <;> omega)
  have h1 := twoLegHit_passageTime_triangle ω y (q (σ * (i : ℤ))) (q (σ * (m : ℤ)))
  have h2 := twoLegHit_passageTime_triangle ω y (q (σ * (m : ℤ))) (q (σ * (j : ℤ)))
  obtain ⟨p₁, hp₁, -⟩ := hω.2.2 y (q (σ * (m : ℤ)))
  obtain ⟨p₂, hp₂, hl, hv⟩ := twoLegHit_arm ω q hbi σ hσ m j hj.le
  refine ⟨p₁, p₂, hp₁, hl, hv, ?_⟩
  unfold IsGeodesic
  apply NNReal.coe_injective
  rw [Glue.walkCost_append, NNReal.coe_add, twoLegHit_walkCost_of_isGeodesic hp₁,
    twoLegHit_walkCost_of_isGeodesic hp₂]
  linarith

end AhlbergHoffman.A2.EndBoundary
