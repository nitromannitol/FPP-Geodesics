/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Planar

/-!
# Fixed-slope uniqueness: shared formulas

Formulas used by the helper lemmas of the proof of fixed-slope uniqueness:
the half-plane and its boundary parametrization, restricted passage times, restricted rays and their limits, the
end order in normal/transverse coordinates, boundary sums, good indices, the boundary drift, prefix convergence and the
witness coordinates. Definitions only; no assumption is bundled.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

-- Literal source formulas; intended file: FixedSlope/BasicAux.lean.
abbrev fixedHalfPlane (n a : Z2) : Set Z2 := {z | normalCoord n a ≤ normalCoord n z}
abbrev fixedTau (n : Z2) : Z2 := (-n.2, n.1)
abbrev fixedBoundaryPoint (n a : Z2) (j : ℤ) : Z2 :=
  a + cutThickness n • (if n.1 = 0 then (0, n.2) else (n.1, 0)) + j • fixedTau n
abbrev fixedBoundaryParam (n a : Z2) (p : ℤ → fixedHalfPlane n a) : Prop :=
  ∀ j, (p j : Z2) = fixedBoundaryPoint n a j
abbrev fixedUnderlying {H : Set Z2} (g : ℕ → H) : ℕ → Z2 := fun k => (g k : Z2)
abbrev fixedNoTies (ω : Config) : Prop :=
  ∀ (x y : Z2) (p q : grid.Walk x y), p.IsPath → q.IsPath →
    walkCost ω p = walkCost ω q → p = q
noncomputable def fixedRestrictedTime (ω : Config) (H : Set Z2) (x y : H) : ℝ≥0∞ :=
  ⨅ q : {q : grid.Walk (x : Z2) (y : Z2) // ∀ z ∈ q.support, z ∈ H},
    (walkCost ω q.1 : ℝ≥0∞)
abbrev fixedMinimizes (ω : Config) (H : Set Z2) {x y : H}
    (q : grid.Walk (x : Z2) (y : Z2)) : Prop :=
  (∀ z ∈ q.support, z ∈ H) ∧ (walkCost ω q : ℝ≥0∞) = fixedRestrictedTime ω H x y
abbrev fixedRestrictedRay (ω : Config) (H : Set Z2) (g : ℕ → H) : Prop :=
  ∃ hg : ∀ k, grid.Adj (g k : Z2) (g (k + 1) : Z2), ∀ i l,
    (walkCost ω (raySegment (fixedUnderlying g) hg i l) : ℝ≥0∞) =
      fixedRestrictedTime ω H (g i) (g (i + l))
abbrev fixedRestrictedLimits (ω : Config) (H : Set Z2) (g : ℕ → H)
    (B : H → H → ℝ) : Prop :=
  ∀ x y, Tendsto (fun k => (fixedRestrictedTime ω H x (g k)).toReal -
    (fixedRestrictedTime ω H y (g k)).toReal) atTop (𝓝 (B x y))
abbrev fixedCoords (n : Z2) (g : ℕ → Z2) : ℕ → Z2 :=
  fun k => (normalCoord n (g k), transverseCoord n (g k))
abbrev fixedEndLE (n : Z2) (g h : ℕ → Z2) : Prop :=
  Coalesce g h ∨ Planar.EventuallyBelow (fixedCoords n g) (fixedCoords n h)
noncomputable def fixedBoundarySum (W : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then ∑ k ∈ Finset.range j.toNat, W (k : ℤ)
  else -∑ k ∈ Finset.range (-j).toNat, W (-(k : ℤ) - 1)
abbrev fixedGood {H : Set Z2} (G : Z2 → ℕ → Z2) (p : ℤ → H) (j : ℤ) : Prop :=
  ∀ k, G (p j : Z2) k ∈ H
abbrev fixedBoundaryDrift {H : Set Z2} (r : Plane →L[ℝ] ℝ) (n : Z2)
    (p : ℤ → H) (B : H → H → ℝ) : Prop :=
  Tendsto (fun j : ℤ => |B (p 0) (p j) - r (toPlane (j • fixedTau n))| / |(j : ℝ)|)
    cofinite (𝓝 0)
abbrev fixedPrefixConverges (ω : Config) (H : Set Z2) (x : H)
    (R g : ℕ → H) : Prop :=
  ∀ K : ℕ, ∀ᶠ t in atTop, ∀ q : grid.Walk (x : Z2) (g t : Z2),
    fixedMinimizes ω H q → K < q.length ∧ ∀ k ≤ K, q.getVert k = (R k : Z2)

-- Countable-coordinate witness, including the full Busemann function explicitly.
abbrev fixedWitnessSpace (H : Set Z2) :=
  (ℕ → H) × ((Z2 → Z2 → ℝ) × (H → H → ℝ))
abbrev fixedWitnessRelation (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (r : Plane →L[ℝ] ℝ)
    (B0 : Config → fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (σ ε : ℝ) : Set (Config × fixedWitnessSpace (fixedHalfPlane n a)) :=
  {q | IsRay q.1 (fixedUnderlying q.2.1) ∧
    IsBusemann q.1 (fixedUnderlying q.2.1) q.2.2.1 ∧
    Tendsto (fun z : Z2 => |q.2.2.1 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) ∧
    fixedRestrictedLimits q.1 (fixedHalfPlane n a) q.2.1 q.2.2.2 ∧
    ε < σ * (q.2.2.2 (p 0) (p 1) - B0 q.1 (p 0) (p 1))}

end AhlbergHoffman.A2.PartA
