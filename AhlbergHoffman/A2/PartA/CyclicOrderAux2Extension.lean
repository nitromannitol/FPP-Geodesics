/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Cones
public import AhlbergHoffman.R418.Deductions.Basic

/-!
# Extending a branching prefix through a direction absent from other rays
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open Planar R418

theorem exists_prefix_extension_avoiding {ι : Type*} [Finite ι]
    {a : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (b : ι → ℕ → ℤ × ℤ) {u : Plane} (hu : u ∈ dir a)
    (hb : ∀ j, u ∉ dir (b j)) {U : Set Plane} (hU : U ∈ 𝓝 u) (M : ℕ) :
    ∃ f : ℕ → ℤ × ℤ, Planar.IsRay squareLattice f ∧
      (∀ i ≤ M, f i = a i) ∧ (∀ᶠ i in atTop, unitDir (f i) ∈ U) ∧
      ∀ i, (∀ k ≤ i, f k = a k) ∨ ∀ j n, f i ≠ b j n := by
  classical
  have hsep : ∀ j, ∃ V ∈ 𝓝 u, ∀ᶠ n in atTop, unitDir (b j n) ∉ V := by
    intro j
    have hc : ¬ MapClusterPt u atTop (fun n => unitDir (b j n)) :=
      fun hc => hb j ⟨hu.1, hc⟩
    rw [mapClusterPt_iff_frequently] at hc
    push Not at hc
    obtain ⟨V, hV, hVb⟩ := hc
    exact ⟨V, hV, hVb⟩
  choose V hV hVb using hsep
  let W := U ∩ ⋂ j, V j
  have hW : W ∈ 𝓝 u := inter_mem hU (Filter.iInter_mem.mpr hV)
  have hall : ∀ᶠ n in atTop, ∀ j, unitDir (b j n) ∉ V j :=
    Filter.eventually_all.mpr hVb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  let S : Set (ℤ × ℤ) := (⋃ j, b j '' Iic N) ∪ (a '' Iic M)
  have hS : S.Finite :=
    (finite_iUnion fun j => (finite_Iic N).image (b j)).union ((finite_Iic M).image a)
  obtain ⟨R, hR⟩ := (hS.image fun z => ‖toPlane z‖).bddAbove
  have hRa (i : ℕ) (hi : i ≤ M) : ‖toPlane (a i)‖ ≤ R :=
    hR (mem_image_of_mem _ (Or.inr (mem_image_of_mem a hi)))
  have hRb (j : ι) (i : ℕ) (hi : i ≤ N) : ‖toPlane (b j i)‖ ≤ R :=
    hR (mem_image_of_mem _ (Or.inl (mem_iUnion.mpr ⟨j, mem_image_of_mem (b j) hi⟩)))
  obtain ⟨δ, hδ, L, hcone⟩ := exists_ray_in_open_cone hu.1 hW R
  have hnorm : Tendsto (fun n => ‖toPlane (a n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp ha.tendsto_cofinite
  obtain ⟨n, hnear, hfar⟩ := ((hu.2.frequently (Metric.ball_mem_nhds u hδ)).and_eventually
    (hnorm.eventually (eventually_gt_atTop L))).exists
  obtain ⟨e, he, he0, heW⟩ := hcone (a n) hfar hnear
  have hea : ∀ i ≤ M, ∀ k, a i ≠ e k := by
    intro i hi k hik
    have hk := (heW k).1
    rw [← hik] at hk
    exact (not_lt.mpr (hRa i hi)) hk
  have heb : ∀ k j i, e k ≠ b j i := by
    intro k j i hki
    rcases le_or_gt i N with hi | hi
    · have hk := (heW k).1
      rw [hki] at hk
      exact (not_lt.mpr (hRb j i hi)) hk
    · have hmem : unitDir (b j i) ∈ V j := by
        have hw := (heW k).2.2
        rw [hki] at hw
        exact mem_iInter.mp hw j
      exact hN i hi.le j hmem
  obtain ⟨f, hf, hpre, hcoal, hloc⟩ := exists_spliced_ray ha he he0 hea
  obtain ⟨I, J, htail⟩ := hcoal
  refine ⟨f, hf, hpre, ?_, fun i => ?_⟩
  · refine eventually_atTop.mpr ⟨I, fun k hk => ?_⟩
    have ht := htail (k - I)
    rw [Nat.add_sub_of_le hk] at ht
    rw [ht]
    exact (heW _).2.1
  · rcases hloc i with ⟨_, hagree⟩ | ⟨k, hik⟩
    · exact Or.inl hagree
    · exact Or.inr (fun j n => hik ▸ heb k j n)

theorem exists_prefix_extension_of_singleton_or_avoids {ι : Type*} [Finite ι]
    {a : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (b : ι → ℕ → ℤ × ℤ) {u : Plane} (hu : u ∈ dir a)
    (hb : dir a = {u} ∨ ∀ j, u ∉ dir (b j))
    {U : Set Plane} (hU : U ∈ 𝓝 u) (M : ℕ) :
    ∃ f : ℕ → ℤ × ℤ, Planar.IsRay squareLattice f ∧
      (∀ i ≤ M, f i = a i) ∧ (∀ᶠ i in atTop, unitDir (f i) ∈ U) ∧
      ∀ i, (∀ k ≤ i, f k = a k) ∨ ∀ j n, f i ≠ b j n := by
  rcases hb with hsingle | havoid
  · have hdir := Deductions.isDirectedIn_of_dir_subset ha.tendsto_cofinite hsingle.subset
    have hU' : U ∈ 𝓝ˢ ({u} : Set Plane) := by simpa only [nhdsSet_singleton] using hU
    exact ⟨a, ha, fun _ _ => rfl, hdir.2 hU', fun _ => Or.inl (fun _ _ => rfl)⟩
  · exact exists_prefix_extension_avoiding ha b hu havoid hU M

end AhlbergHoffman.A2.PartA
