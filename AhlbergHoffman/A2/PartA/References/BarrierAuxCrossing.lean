/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxGeometry
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxPlanar

/-! # Finite strip crossings for all eight barrier normals -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- Two finite walks crossing a normal strip with opposite endpoint orders meet. -/
theorem barrier_strip_meet {n : Z2} (hn : n ∈ eightNormals)
    {a b x y : Z2} (p : Planar.squareLattice.Walk a b) (q : Planar.squareLattice.Walk x y)
    {L U : ℤ} (hLU : L < U)
    (hp : ∀ z ∈ p.support, L ≤ normalCoord n z ∧ normalCoord n z ≤ U)
    (hq : ∀ z ∈ q.support, L ≤ normalCoord n z ∧ normalCoord n z ≤ U)
    (ha : normalCoord n a = L) (hx : normalCoord n x = L)
    (hb : normalCoord n b = U) (hy : normalCoord n y = U)
    (hax : transverseCoord n a < transverseCoord n x)
    (hyb : transverseCoord n y < transverseCoord n b) :
    ∃ z, z ∈ p.support ∧ z ∈ q.support := by
  obtain ⟨F, hF⟩ := fixed_cut_frame hn
  let f : Planar.squareLattice →g Planar.squareLattice := ⟨F.R, fun h => F.adj h⟩
  have hpm (z : Z2) (hz : z ∈ (p.map f).support) : ∃ w ∈ p.support, f w = z := by
    simpa only [SimpleGraph.Walk.support_map, List.mem_map] using hz
  have hqm (z : Z2) (hz : z ∈ (q.map f).support) : ∃ w ∈ q.support, f w = z := by
    simpa only [SimpleGraph.Walk.support_map, List.mem_map] using hz
  have hlift : (∃ z, z ∈ (p.map f).support ∧ z ∈ (q.map f).support) →
      ∃ z, z ∈ p.support ∧ z ∈ q.support := by
    rintro ⟨z, hzp, hzq⟩
    obtain ⟨v, hv, hvz⟩ := hpm z hzp
    obtain ⟨w, hw, hwz⟩ := hqm z hzq
    have he : v = w := F.injective (hvz.trans hwz.symm)
    exact ⟨v, hv, he ▸ hw⟩
  apply hlift
  rcases hF with ⟨_, hF⟩ | ⟨_, hF⟩
  · have hnF (z : Z2) : (f z).1 = normalCoord n z := (hF z).1
    have htF (z : Z2) : (f z).2 = transverseCoord n z := (hF z).2
    apply Planar.exists_mem_support_of_strip (p.map f) (q.map f)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hpm z hz
      rw [hnF]
      exact hp w hw
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hqm z hz
      rw [hnF]
      exact hq w hw
    · exact (hnF a).trans ha
    · exact (hnF x).trans hx
    · exact (hnF b).trans hb
    · exact (hnF y).trans hy
    · simpa only [htF] using hax
    · simpa only [htF] using hyb
  · have hnF (z : Z2) : (f z).1 + (f z).2 = normalCoord n z := (hF z).1
    have htF (z : Z2) : (f z).2 - (f z).1 = transverseCoord n z := (hF z).2
    have hpN : ∀ z ∈ (p.map f).support, L ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ U := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hpm z hz
      rw [hnF]
      exact hp w hw
    have hqN : ∀ z ∈ (q.map f).support, L ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ U := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hqm z hz
      rw [hnF]
      exact hq w hw
    have hpLen : 0 < (p.map f).length := by
      rw [SimpleGraph.Walk.length_map]
      cases p with
      | nil => omega
      | cons => exact Nat.zero_lt_succ _
    have hqLen : 0 < (q.map f).length := by
      rw [SimpleGraph.Walk.length_map]
      cases q with
      | nil => omega
      | cons => exact Nat.zero_lt_succ _
    obtain ⟨z, hzp, hzq⟩ := Planar.exists_mem_support_of_strip
      (fixedDiagonalWalk (p.map f)) (fixedDiagonalWalk (q.map f))
      (fixedDiagonalWalk_bounds (p.map f) hpN) (fixedDiagonalWalk_bounds (q.map f) hqN)
      (by change 4 * ((f a).1 + (f a).2) = 4 * L; rw [hnF, ha])
      (by change 4 * ((f x).1 + (f x).2) = 4 * L; rw [hnF, hx])
      (by change 4 * ((f b).1 + (f b).2) = 4 * U; rw [hnF, hb])
      (by change 4 * ((f y).1 + (f y).2) = 4 * U; rw [hnF, hy])
      (by change 4 * ((f a).2 - (f a).1) < 4 * ((f x).2 - (f x).1); rw [htF, htF]; omega)
      (by change 4 * ((f y).2 - (f y).1) < 4 * ((f b).2 - (f b).1); rw [htF, htF]; omega)
    exact fixedDiagonalWalk_meet (p.map f) (q.map f) hpLen hqLen hzp hzq

end AhlbergHoffman.A2.PartA
