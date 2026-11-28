/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxStabilization
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAux

/-! # Late restricted minimizers cross a reference ray that separates the boundary roots -/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_prefix_meet {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    {Rj g : ℕ → fixedHalfPlane n a}
    (hRj : fixedRestrictedRay ω (fixedHalfPlane n a) Rj)
    (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    (hRjf : Tendsto (fun k => normalCoord n (Rj k : Z2)) atTop atTop)
    (hgf : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop)
    (hnc : ¬ Coalesce (fixedUnderlying g) (fixedUnderlying Rj))
    (i j : ℤ) (hRj0 : Rj 0 = p j)
    (hside : (i < j ∧ Planar.EventuallyBelow (fixedCoords n (fixedUnderlying Rj))
        (fixedCoords n (fixedUnderlying g))) ∨
      (j < i ∧ Planar.EventuallyBelow (fixedCoords n (fixedUnderlying g))
        (fixedCoords n (fixedUnderlying Rj)))) :
    ∀ᶠ t in atTop, ∀ q : grid.Walk (p i : Z2) (g t : Z2),
      fixedMinimizes ω (fixedHalfPlane n a) q → ∃ m, (Rj m : Z2) ∈ q.support := by
  classical
  obtain ⟨K0, hK0⟩ := fixed_restrictedRay_disjoint_tails hω hties n hn a hg hRj hnc
  obtain ⟨M, hM⟩ := Planar.exists_bound_range (fun m => normalCoord n (Rj m : Z2)) K0
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hgf.eventually (eventually_ge_atTop M))
  have hdis : ∀ t ≥ max K0 T, ∀ s m, (g (t + s) : Z2) ≠ (Rj m : Z2) := by
    intro t ht s m he
    by_cases hm : K0 ≤ m
    · exact hK0 (t + s) m (by omega) hm he
    · have h1 := hM m (by omega)
      have h2 := hT (t + s) (by omega)
      rw [← he] at h1
      omega
  refine eventually_atTop.mpr ⟨max K0 T, fun t ht q hq => ?_⟩
  let f : grid →g Planar.squareLattice :=
    { toFun := id, map_rel' := fun hab => Glue.grid_eq_squareLattice ▸ hab }
  let q' := q.map f
  have hqs : q'.support = q.support := by simp [q', f]
  let U := prependRay q' (fun k => (g (t + k) : Z2))
  have hg' : ∀ k, Planar.squareLattice.Adj (g k : Z2) (g (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ hg.1 k
  have hRj' : ∀ k, Planar.squareLattice.Adj (Rj k : Z2) (Rj (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ hRj.1 k
  have hUa := fixed_prependRay_adj q'
    (fun k => by simpa only [Nat.add_assoc] using hg' (t + k)) (by simp only [Nat.add_zero]; rfl)
  have hUc : Coalesce (fixedUnderlying g) U :=
    ⟨t, q'.length, fun k => (prependRay_tail q' (g := fun k => (g (t + k) : Z2))
      (by simp only [Nat.add_zero]; rfl) k).symm⟩
  have hUk : ∀ k, (U k ∈ q.support) ∨ (∃ s, U k = (g (t + s) : Z2)) := by
    intro k
    by_cases hk : k ≤ q'.length
    · left
      have : q'.getVert k ∈ q.support := hqs ▸ q'.getVert_mem_support k
      rwa [show U k = q'.getVert k from prependRay_prefix _ _ hk]
    · right
      exact ⟨k - q'.length, by simp only [U, prependRay, ite_eq_right hk]⟩
  have hUH : ∀ k, normalCoord n a ≤ normalCoord n (U k) := by
    intro k
    rcases hUk k with h | ⟨s, hs⟩
    · exact hq.1 _ h
    · rw [hs]; exact (g (t + s)).property
  have hU0 : U 0 = (p i : Z2) := prependRay_zero _ _
  have hUs : Tendsto (fun k => normalCoord n (U k)) atTop atTop :=
    fixed_normal_tendsto_of_coalesce n hgf hUc
  have hcR : Coalesce (fixedUnderlying Rj) (fixedUnderlying Rj) := ⟨0, 0, fun _ => rfl⟩
  have hbelow := fixed_below_congr_coalesce hn hg' hRj' hgf hRjf hUc hcR
  have hbelow' := fixed_below_congr_coalesce hn hRj' hg' hRjf hgf hcR hUc
  have hRH : ∀ k, normalCoord n a ≤ normalCoord n (fixedUnderlying Rj k) :=
    fun k => (Rj k).property
  have hR0 : fixedUnderlying Rj 0 = (p j : Z2) := congrArg Subtype.val hRj0
  have hdU : ∀ s m, U s = (Rj m : Z2) → ∃ m', (Rj m' : Z2) ∈ q.support := by
    intro s m he
    rcases hUk s with h | ⟨s', hs'⟩
    · exact ⟨m, he ▸ h⟩
    · exact absurd (hs'.symm.trans he) (hdis t ht s' m)
  rcases hside with ⟨hij, hb⟩ | ⟨hij, hb⟩
  · obtain ⟨s, s', hss⟩ := fixed_meet_boundary hn a (up := U) (lo := fixedUnderlying Rj)
      hUa hRj' hUH hRH
      (by rw [hU0, hp i]; exact fixedBoundaryPoint_normal hn a i)
      (by rw [hR0, hp j]; exact fixedBoundaryPoint_normal hn a j)
      (by rw [hU0, hR0, hp i, hp j]; exact fixedBoundaryPoint_transverse_lt hn a hij)
      hUs hRjf (hbelow'.mp hb)
    exact hdU s s' hss
  · obtain ⟨s, s', hss⟩ := fixed_meet_boundary hn a (up := fixedUnderlying Rj) (lo := U)
      hRj' hUa hRH hUH
      (by rw [hR0, hp j]; exact fixedBoundaryPoint_normal hn a j)
      (by rw [hU0, hp i]; exact fixedBoundaryPoint_normal hn a i)
      (by rw [hU0, hR0, hp i, hp j]; exact fixedBoundaryPoint_transverse_lt hn a hij)
      hRjf hUs (hbelow.mp hb)
    exact hdU s' s hss.symm

end AhlbergHoffman.A2.PartA
