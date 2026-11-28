/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAux

/-!
# Restricted rays and their translates

Bridges from the subtype formulation of the restricted rays to `IsRayIn`, and translation of a
restricted ray along the period.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2 AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem dl3_passageTimeIn_eq (ω : Config) (H : Set Z2) (x y : H) :
    passageTimeIn ω H x y = fixedRestrictedTime ω H x y := by
  unfold passageTimeIn fixedRestrictedTime
  exact iInf_subtype' (p := fun q : grid.Walk (x : Z2) (y : Z2) => ∀ z ∈ q.support, z ∈ H)
    (f := fun q _ => (walkCost ω q : ℝ≥0∞))

theorem dl3_adj_add {x y : Z2} (z : Z2) (h : grid.Adj x y) : grid.Adj (x + z) (y + z) :=
  (gridTranslate z).map_adj_iff.2 h

theorem dl3_latticeShift_edge (z : Z2) (ω : Config) {x y : Z2} (h : grid.Adj x y) :
    latticeShift z ω ⟨s(x, y), h⟩ = ω ⟨s(x + z, y + z), dl3_adj_add z h⟩ := by
  rfl

/-- A restricted ray for the shifted configuration, translated back, is a restricted ray. -/
theorem dl3_isRayIn_shift (ω : Config) (z : Z2) {H : Set Z2} (hH : ∀ x : Z2, x ∈ H ↔ x + z ∈ H)
    (g : ℕ → H) (hg : fixedRestrictedRay (latticeShift z ω) H g) :
    IsRayIn ω H (fun k => (g k : Z2) + z) := by
  obtain ⟨hadj, hcost⟩ := hg
  have hadj' : ∀ k, grid.Adj ((g k : Z2) + z) ((g (k + 1) : Z2) + z) := fun k =>
    dl3_adj_add z (hadj k)
  refine ⟨hadj', fun k => (hH _).1 (g k).property, fun i m => ?_⟩
  have hshift := fixedRay_restrictedTime_latticeShift (ω := ω) z hH (g i) (g (i + m))
  have h1 := hcost i m
  rw [hshift] at h1
  have hmem : ∀ k, (g k : Z2) + z ∈ H := fun k => (hH _).1 (g k).property
  have e1 : passageTimeIn ω H ((g i : Z2) + z) ((g (i + m) : Z2) + z) =
      fixedRestrictedTime ω H ⟨(g i : Z2) + z, hmem i⟩ ⟨(g (i + m) : Z2) + z, hmem (i + m)⟩ :=
    dl3_passageTimeIn_eq ω H ⟨_, hmem i⟩ ⟨_, hmem (i + m)⟩
  rw [e1]
  have hreal : (walkCost ω (raySegment (fun k => (g k : Z2) + z) hadj' i m) : ℝ) =
      (walkCost (latticeShift z ω) (raySegment (fixedUnderlying g) hadj i m) : ℝ) := by
    rw [AhlbergHoffman.R418.Exist.walkCost_raySegment, AhlbergHoffman.R418.Exist.walkCost_raySegment]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dl3_latticeShift_edge]
  have hnn : walkCost ω (raySegment (fun k => (g k : Z2) + z) hadj' i m) =
      walkCost (latticeShift z ω) (raySegment (fixedUnderlying g) hadj i m) :=
    NNReal.coe_injective hreal
  rw [hnn]
  exact h1

end AhlbergHoffman.A2.PartD
