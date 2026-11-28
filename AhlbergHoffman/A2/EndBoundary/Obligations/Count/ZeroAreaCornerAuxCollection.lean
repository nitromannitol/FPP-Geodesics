/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmEvents
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmCovariance
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.R418.Rayb.Supporting

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Membership in a prescribed singleton-direction group follows the represented end. -/
theorem cornerArea_covariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (u : Plane) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (i j : ℕ),
      (∀ x k, H j (latticeShift z ω) x k = H i ω (x + z) k - z) →
      (dir (H j (latticeShift z ω) 0) = {u} ↔ dir (H i ω 0) = {u}) := by
  filter_upwards [ae_isMetricConfig P hP, hHB.2.2.1] with ω hω hr z i j heq
  have hpath : H j (latticeShift z ω) 0 = fun k => H i ω z k - z := by
    funext k
    simpa only [zero_add] using heq 0 k
  have hesc : Tendsto (H i ω z) atTop cofinite := by
    have h := (R418.isRay_injective_of_pos hω.1 ((hr i).1.isRay z)).tendsto_cofinite
    simpa only [Nat.cofinite_eq_atTop] using h
  rw [hpath, (arm_properties_latticeShift ω z).1 _ hesc,
    (arm_properties_latticeShift ω z).2.2.1 _ _ ((hr i).1.coalesce z 0)]

/-- Full-group ergodicity also applies to events invariant almost surely. -/
theorem cornerArea_dichotomy (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (E : Set Config) (hm : MeasurableSet E)
    (hc : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, latticeShift z ω ∈ E ↔ ω ∈ E) :
    (∀ᵐ ω ∂P, ω ∉ E) ∨ (∀ᵐ ω ∂P, ω ∈ E) := by
  let S : Set Config := ⋂ z : ℤ × ℤ, latticeShift z ⁻¹' E
  have hSm : MeasurableSet S := MeasurableSet.iInter fun z => hm.preimage (measurable_latticeShift z)
  have hS : ∀ ω, ω ∈ S ↔ ∀ z : ℤ × ℤ, latticeShift z ω ∈ E := by
    intro ω
    simp only [S, mem_iInter, mem_preimage]
  have hSE : ∀ᵐ ω ∂P, ω ∈ S ↔ ω ∈ E := by
    filter_upwards [hc] with ω hω
    rw [hS]
    exact ⟨fun h => (hω 0).mp (h 0), fun h z => (hω z).mpr h⟩
  have hSinv : ∀ z, latticeShift z ⁻¹' S = S := by
    intro z
    ext ω
    simp only [mem_preimage, hS, latticeShift_latticeShift]
    constructor
    · intro h w
      simpa only [add_sub_cancel] using h (w - z)
    · intro h w
      exact h (z + w)
  rcases hP.ergodic.2 S hSm hSinv with hz | ho
  · left
    have hnull : ∀ᵐ ω ∂P, ω ∉ S := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hnull, hSE] with ω hn he
    exact fun h => hn (he.mpr h)
  · right
    have hfull : ∀ᵐ ω ∂P, ω ∈ S := (mem_ae_iff_prob_eq_one hSm).mpr ho
    filter_upwards [hfull, hSE] with ω hs he
    exact he.mp hs

/-- Replacing each member by an identical member of another enumeration can only increase the supremum. -/
theorem cornerArea_faceSup_le (ω : Config) {ι κ : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (H' : κ → ℤ × ℤ → ℕ → ℤ × ℤ) (B' : κ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (h : ∀ i, ∃ j, H' j = H i ∧ B' j = B i) (W : List (ℤ × ℤ)) :
    faceSup ω H B W ≤ faceSup ω H' B' W := by
  classical
  choose f hfH hfB using h
  refine iSup₂_le fun l hl => ?_
  have hH : (l.map f).map (fun j => H' j 0) = l.map (fun i => H i 0) := by
    simp only [List.map_map, Function.comp_def, hfH]
  have hB : (l.map f).map (fun j => B' j 0) = l.map (fun i => B i 0) := by
    simp only [List.map_map, Function.comp_def, hfB]
  have hccw : IsCCWEndList ((l.map f).map fun j => H' j 0) := hH ▸ hl
  have hh := le_faceSup ω H' B' W (l.map f) hccw
  rwa [hB] at hh

end AhlbergHoffman.A2.EndBoundary
