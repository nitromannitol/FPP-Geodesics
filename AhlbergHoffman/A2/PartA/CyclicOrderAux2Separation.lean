/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Chart
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Directions
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Intervals
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Selected

/-!
# Cyclic order from weakly ordered direction sets in a slit chart
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem endsCCW_of_weakly_ordered_directions {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hb : Planar.IsRay Planar.squareLattice b)
    (hc : Planar.IsRay Planar.squareLattice c)
    (hab : (range a ∩ range b).Finite) (hbc : (range b ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite)
    {φ : ℂ} (hφ : ‖φ‖ = 1)
    (havoid : ∀ u ∈ dir a ∪ dir b ∪ dir c, planeToComplex u ≠ φ)
    (horder : ∀ u ∈ dir a, ∀ v ∈ dir b, ∀ w ∈ dir c,
      slitAngle φ u ≤ slitAngle φ v ∧ slitAngle φ v ≤ slitAngle φ w)
    (hsingle : ∀ u : Plane, ¬(dir a = {u} ∧ dir b = {u}) ∧
      ¬(dir b = {u} ∧ dir c = {u}) ∧ ¬(dir a = {u} ∧ dir c = {u})) :
    EndsCCW a b c := by
  obtain ⟨hane, hacomp, haconn⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray ha
  obtain ⟨hbne, hbcomp, hbconn⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray hb
  obtain ⟨hcne, hccomp, hcconn⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray hc
  let f := slitAngle φ
  have hca : ContinuousOn f (dir a) := fun u hu =>
    (continuousAt_slitAngle hφ hu.1 (havoid u (Or.inl (Or.inl hu)))).continuousWithinAt
  have hcb : ContinuousOn f (dir b) := fun u hu =>
    (continuousAt_slitAngle hφ hu.1 (havoid u (Or.inl (Or.inr hu)))).continuousWithinAt
  have hcc : ContinuousOn f (dir c) := fun u hu =>
    (continuousAt_slitAngle hφ hu.1 (havoid u (Or.inr hu))).continuousWithinAt
  have hsub {g : ℕ → ℤ × ℤ} : dir g ⊆ Metric.sphere (0 : Plane) 1 :=
    fun u hu => mem_sphere_zero_iff_norm.mpr hu.1
  have hinj := slitAngle_injOn_sphere hφ
  have hsingle_image {g : ℕ → ℤ × ℤ} {u : Plane} (hu : u ∈ dir g) {x : ℝ}
      (he : f '' dir g = {x}) : dir g = {u} := by
    have hfu : f u = x := mem_singleton_iff.mp (he ▸ mem_image_of_mem f hu)
    ext v
    constructor
    · intro hv
      have hfv : f v = x := mem_singleton_iff.mp (he ▸ mem_image_of_mem f hv)
      exact hinj (hsub hv) (hsub hu) (hfv.trans hfu.symm)
    · rintro rfl
      exact hu
  have hnoimage (g h : ℕ → ℤ × ℤ) (hgne : (dir g).Nonempty) (hhne : (dir h).Nonempty)
      (hno : ∀ u, ¬(dir g = {u} ∧ dir h = {u})) :
      ∀ x, ¬(f '' dir g = {x} ∧ f '' dir h = {x}) := by
    rintro x ⟨hgx, hhx⟩
    obtain ⟨u, hu⟩ := hgne
    obtain ⟨v, hv⟩ := hhne
    have hfu : f u = x := mem_singleton_iff.mp (hgx ▸ mem_image_of_mem f hu)
    have hfv : f v = x := mem_singleton_iff.mp (hhx ▸ mem_image_of_mem f hv)
    have huv : u = v := hinj (hsub hu) (hsub hv) (hfu.trans hfv.symm)
    exact hno u ⟨hsingle_image hu hgx, huv ▸ hsingle_image hv hhx⟩
  have hST : ∀ s ∈ f '' dir a, ∀ t ∈ f '' dir b, s ≤ t := by
    rintro s ⟨u, hu, rfl⟩ t ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := hcne
    exact (horder u hu v hv w hw).1
  have hTU : ∀ t ∈ f '' dir b, ∀ u ∈ f '' dir c, t ≤ u := by
    rintro t ⟨v, hv, rfl⟩ s ⟨w, hw, rfl⟩
    obtain ⟨u, hu⟩ := hane
    exact (horder u hu v hv w hw).2
  obtain ⟨s, hs, t, ht, r, hr, hst, htr, hch₁, hch₂⟩ :=
    exists_selected_points_of_ordered_compact_sets
      (hacomp.image_of_continuousOn hca) (hbcomp.image_of_continuousOn hcb)
      (hccomp.image_of_continuousOn hcc) (haconn.image f hca) (hbconn.image f hcb)
      (hcconn.image f hcc) hST hTU
      (hnoimage a b hane hbne (fun u => (hsingle u).1))
      (hnoimage b c hbne hcne (fun u => (hsingle u).2.1))
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨v, hv, rfl⟩ := ht
  obtain ⟨w, hw, rfl⟩ := hr
  have hchoice₁ : dir a = {u} ∨ u ∉ dir b ∧ u ∉ dir c := by
    rcases hch₁ with hsingle | hother
    · exact Or.inl (hsingle_image hu hsingle)
    · exact Or.inr ⟨fun hp => hother.1 (mem_image_of_mem f hp),
        fun hp => hother.2 (mem_image_of_mem f hp)⟩
  have hchoice₂ : dir b = {v} ∨ v ∉ dir c := by
    rcases hch₂ with hsingle | hother
    · exact Or.inl (hsingle_image hv hsingle)
    · exact Or.inr (fun hp => hother (mem_image_of_mem f hp))
  exact endsCCW_of_selected_directions_of_finite_intersections ha hb hc hab hbc hac
    hu hv hw hchoice₁ hchoice₂ (argCCW_of_slitAngle_lt hφ hu.1 hv.1 hw.1 hst htr)

end AhlbergHoffman.A2.PartA
