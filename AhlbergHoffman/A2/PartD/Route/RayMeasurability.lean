/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Select.Extendable

/-!
# Borel measurability of the ray set and of ray-extendibility

The set of pairs `(ω, g)` with `g` a ray from `x` is measurable, and for each root and finite
prefix the event that a ray with that prefix exists is measurable, for every configuration.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

/-- A path is a ray from `x` iff it has geodesic walk approximations from `x` of every length. -/
private theorem mem_rays_iff_approx (ω : Config) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    g ∈ rays ω x ↔ ∀ k, ∃ z, ∃ p : grid.Walk x z, IsGeodesic ω p ∧ k ≤ p.length ∧
      ∀ i ≤ k, p.getVert i = g i := by
  constructor
  · intro hg k
    obtain ⟨p, hp, hlen, hpg⟩ := R418.Trap.exists_walk_of_ray hg k
    exact ⟨g k, p, hp, hlen.symm.le, hpg⟩
  · exact R418.Trap.mem_rays_of_approx

theorem measurableSet_setOf_mem_rays (x : ℤ × ℤ) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ rays p.1 x} := by
  classical
  have hwalk (k : ℕ) (z : ℤ × ℤ) (w : grid.Walk x z) :
      MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | IsGeodesic p.1 w ∧ k ≤ w.length ∧
        ∀ i ≤ k, w.getVert i = p.2 i} := by
    have hgeo : MeasurableSet {ω : Config | IsGeodesic ω w} := by
      change MeasurableSet {ω : Config | walkCost ω w = passageTime ω x z}
      exact measurableSet_eq_fun (Shape.measurable_walkCost w) (Shape.measurable_passageTime x z)
    have hcyl : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | k ≤ w.length ∧
        ∀ i ≤ k, w.getVert i = p.2 i} := by
      by_cases hk : k ≤ w.length
      · have : {p : Config × (ℕ → ℤ × ℤ) | k ≤ w.length ∧ ∀ i ≤ k, w.getVert i = p.2 i} =
            ⋂ i ∈ Finset.range (k + 1), {p | p.2 i = w.getVert i} := by
          ext p
          simp only [hk, true_and, mem_ofPred_eq, mem_iInter, Finset.mem_range]
          exact ⟨fun h i hi => (h i (by omega)).symm, fun h i hi => (h i (by omega)).symm⟩
        rw [this]
        refine Finset.measurableSet_biInter _ fun i _ => ?_
        exact (measurable_pi_apply i |>.comp measurable_snd) (measurableSet_singleton _)
      · simp [hk]
    have := (measurable_fst hgeo).inter hcyl
    convert this using 1
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  have heq : {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ rays p.1 x} =
      ⋂ k : ℕ, ⋃ z : ℤ × ℤ, ⋃ w : grid.Walk x z,
        {p : Config × (ℕ → ℤ × ℤ) | IsGeodesic p.1 w ∧ k ≤ w.length ∧
          ∀ i ≤ k, w.getVert i = p.2 i} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact mem_rays_iff_approx p.1 x p.2
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun z =>
    MeasurableSet.iUnion (hwalk k z)

theorem measurableSet_setOf_exists_ray_prefix (v : ℤ × ℤ) (L : List (ℤ × ℤ)) :
    MeasurableSet {ω : Config | ∃ g ∈ rays ω v, ∀ i (hi : i < L.length), g (i + 1) = L[i]} := by
  classical
  let s : ℕ → ℤ × ℤ := fun i => if i = 0 then v else L.getD (i - 1) v
  have hmeas := PartB.Transfer.measurableSet_hasRayPrefix v L.length s
  convert hmeas using 1
  ext ω
  simp only [mem_ofPred_eq, PartB.Transfer.HasRayPrefix]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [s, hg.1]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [s, h j (by omega), List.getElem?_eq_getElem (show j < L.length by omega)]
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    simpa [s, List.getElem?_eq_getElem hi] using this

end AhlbergHoffman.A2.PartD
