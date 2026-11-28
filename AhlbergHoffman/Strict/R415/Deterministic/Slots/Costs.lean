/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Carrier
public import AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
public import AhlbergHoffman.Strict.Roads.WindowDefect
import AhlbergHoffman.Infra.RayGlue
import Mathlib.Tactic.Ring

/-! # Corrected path costs, the primary selector and exact attachment identities

A corrected cost subtracts the face functional of the displacement and the endpoint
gauges, so concatenation telescopes exactly. The primary selector keeps the baseline on a
tie, including a zero-cost tie. The cost of the physical wall–link–wall crossing
is the link's center-adjusted cost plus the two residual wall arms; these are
the arms whose expectation is bounded by `C₁ s β`.

The retained-environment agreement at the end is a statement about two arbitrary
edge-weight functions.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Corrected costs and the primary selector -/

/-- The physical cost of a lattice walk minus the face functional of its displacement,
corrected by the gauge `g₀` at its start and `g₁` at its end. -/
def correctedPathCost (h : Plane →L[ℝ] ℝ) (ω : Config) {x y : ℤ × ℤ}
    (p : grid.Walk x y) (g₀ g₁ : ℝ) : ℝ :=
  (walkCost ω p : ℝ) - h (toPlane y - toPlane x) - g₁ + g₀

theorem correctedPathCost_append (h : Plane →L[ℝ] ℝ) (ω : Config) {x y z : ℤ × ℤ}
    (p : grid.Walk x y) (q : grid.Walk y z) (g₀ g₁ g₂ : ℝ) :
    correctedPathCost h ω (p.append q) g₀ g₂ =
      correctedPathCost h ω p g₀ g₁ + correctedPathCost h ω q g₁ g₂ := by
  simp only [correctedPathCost, Glue.walkCost_append, NNReal.coe_add, map_sub]
  ring

/-- The first argument is retained on equality, including zero-cost ties. -/
def selectPrimary {X : Type*} (B L : ℝ) (baseline link : X) : X :=
  if B ≤ L then baseline else link

/-! ### Forward portions and attached crossings -/

theorem cost_forwardPortion (ω : Config) (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) :
    (walkCost ω (forwardPortion R i j hij) : ℝ) =
      Roads.costPrimitive ω R j - Roads.costPrimitive ω R i := by
  have he : i + ((j - i).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hij)]
    omega
  rw [forwardPortion, Glue.walkCost_copy, Roads.occurrenceWalk_cost, he]

/-- The gauge-corrected signed road cost between two occurrence coordinates. -/
def correctedOccurrenceCost (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (u v : ℝ) : ℝ :=
  P2.rawOccurrenceCost h ω R u v - P2.interpolatedGauge h ω R g v +
    P2.interpolatedGauge h ω R g u

theorem correctedOccurrenceCost_add (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (u v w : ℝ) :
    correctedOccurrenceCost h ω R g u v + correctedOccurrenceCost h ω R g v w =
      correctedOccurrenceCost h ω R g u w := by
  simp only [correctedOccurrenceCost, ← P2.rawOccurrenceCost_add h ω R u v w]
  ring

theorem correctedPathCost_forwardPortion (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) (a b : ℝ) :
    correctedPathCost h ω (forwardPortion R i j hij) a b =
      P2.rawOccurrenceCost h ω R i j - b + a := by
  simp only [correctedPathCost, cost_forwardPortion, P2.rawOccurrenceCost,
    P2.signedOccurrencePrimitive, Roads.interpolateSequence_int, P1.walkPoint_int, map_sub]
  ring

/-- The center-adjusted cost of a vertex-ended physical link: signed arms from the
two center levels `a`, `b` to the link's occurrences plus the corrected link cost. -/
def vertexCenterCost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R S : ParametrizedWalk) (g k : ℤ → ℝ) (a b : ℝ) (l r : ℤ)
    (p : grid.Walk (R.1.1 l) (S.1.1 r)) : ℝ :=
  correctedOccurrenceCost h ω R g a l +
    correctedPathCost h ω p (P2.interpolatedGauge h ω R g l)
      (P2.interpolatedGauge h ω S k r) +
    correctedOccurrenceCost h ω S k r b

/-! ### Retained environments

A completed world keeps the actual weights on a retained edge set `T`. A walk all
of whose edges lie in `T` therefore has the same cost in the completed world as in
the original environment. -/

theorem walkCost_congr {ω ω' : Config} {x y : ℤ × ℤ} (p : grid.Walk x y)
    (h : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    walkCost ω p = walkCost ω' p := by
  unfold walkCost
  congr 1
  exact List.map_congr_left h

theorem correctedPathCost_congr (h : Plane →L[ℝ] ℝ) {ω ω' : Config} {x y : ℤ × ℤ}
    (p : grid.Walk x y)
    (hω : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) (g₀ g₁ : ℝ) :
    correctedPathCost h ω p g₀ g₁ = correctedPathCost h ω' p g₀ g₁ := by
  simp only [correctedPathCost, walkCost_congr p hω]

end AhlbergHoffman.Strict.R415.Deterministic.Slots
