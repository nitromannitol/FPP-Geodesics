/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxStabilization
public import AhlbergHoffman.A2.PartA.FixedSlope.GoodIndicesAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-! # Restricted rays from good canonical boundary roots -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_exists_restricted_ray_from_boundary
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (G : Z2 → ℕ → Z2) (hG : ∀ x, G x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (G x) (G y))
    (hgood : ∀ b : ℤ,
      (∃ i < b, fixedGood G p i) ∧ (∃ j > b, fixedGood G p j))
    (g : ℕ → fixedHalfPlane n a) (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    (hcg : Coalesce (fixedUnderlying g) (G 0))
    (hforward : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop) (b : ℤ) :
    ∃ R : ℕ → fixedHalfPlane n a,
      R 0 = p b ∧ fixedRestrictedRay ω (fixedHalfPlane n a) R ∧
        Coalesce (fixedUnderlying R) (fixedUnderlying g) ∧
        fixedPrefixConverges ω (fixedHalfPlane n a) (p b) R g := by
  obtain ⟨⟨i, hib, hi⟩, ⟨j, hbj, hj⟩⟩ := hgood b
  let L : ℕ → fixedHalfPlane n a := fun k => ⟨G (p i : Z2) k, hi k⟩
  let U : ℕ → fixedHalfPlane n a := fun k => ⟨G (p j : Z2) k, hj k⟩
  have hL : fixedRestrictedRay ω (fixedHalfPlane n a) L :=
    fixedRestrictedRay_of_isRay (hG (p i : Z2)).2
  have hU : fixedRestrictedRay ω (fixedHalfPlane n a) U :=
    fixedRestrictedRay_of_isRay (hG (p j : Z2)).2
  obtain ⟨M, hM⟩ := fixed_eventually_minimizers_meet_merger hω hties n hn a p hp hib hbj
    L U g hL hU (Subtype.ext (hG (p i : Z2)).1) (Subtype.ext (hG (p j : Z2)).1)
    (coalesce_trans (hcoal (p i : Z2) 0) (coalesce_symmetric hcg))
    (coalesce_trans (hcoal (p j : Z2) 0) (coalesce_symmetric hcg)) hforward
  exact fixed_exists_ray_of_eventual_merger hω hties n hn a (p b) g hg M hM

end AhlbergHoffman.A2.PartA
