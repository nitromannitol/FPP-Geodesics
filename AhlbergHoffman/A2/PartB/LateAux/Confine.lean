/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine.Boundary
public import AhlbergHoffman.A2.PartB.LateAux.Confine.EndSide
public import AhlbergHoffman.A2.PartB.LateAux.Confine.StairCone
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides

/-! # Confinement of a sector to a cone neighbourhood, given the west end order

The sector between two boundary rays is confined to a bounded neighbourhood of the cone, provided
no lattice ray running off to the west of the frame is counterclockwise between them (`hwest`). -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set

/-- Reduction of the confinement helper to the end-order statement `hwest`: every simple lattice
ray escaping to the west of the frame `A` is not strictly between `L` and `U`. -/
theorem sector_subset_cone_neighborhood_of_west {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} {v : ℤ × ℤ}
    (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hg : g ∈ rays ω v)
    (hLU : ¬ Coalesce L U) (hsect : EndsIcc L U g)
    (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hwest : ∀ h : ℕ → ℤ × ℤ,
      (∃ B κ : ℝ, 0 < κ ∧ ∀ k : ℕ,
        (A (toPlane (h k))) 0 + |(A (toPlane (h k))) 1| ≤ B - κ * k) → ¬ EndsCCW L h U)
    {c : ℝ} (hc : -1 < c ∧ c < 1) {m : ℕ}
    (hcutL : Set.ncard {i : ℕ | (A (toPlane (L i - v))) 0 <
        c * |(A (toPlane (L i - v))) 1|} ≤ m)
    (hfinL : Set.Finite {i : ℕ | (A (toPlane (L i - v))) 0 <
        c * |(A (toPlane (L i - v))) 1|})
    (hcutU : Set.ncard {i : ℕ | (A (toPlane (U i - v))) 0 <
        c * |(A (toPlane (U i - v))) 1|} ≤ m)
    (hfinU : Set.Finite {i : ℕ | (A (toPlane (U i - v))) 0 <
        c * |(A (toPlane (U i - v))) 1|}) :
    ∀ i, ∃ p : Plane, c * |(A p) 1| ≤ (A p) 0 ∧
      ‖toPlane (g i - v) - p‖ ≤ (m : ℝ) + 1 := by
  intro i
  have hnear : ∀ {r : ℕ → ℤ × ℤ}, r ∈ rays ω v →
      Set.ncard {i : ℕ | (A (toPlane (r i - v))) 0 < c * |(A (toPlane (r i - v))) 1|} ≤ m →
      ({i : ℕ | (A (toPlane (r i - v))) 0 < c * |(A (toPlane (r i - v))) 1|}).Finite →
      ∀ j, ∃ p : Plane, c * |(A p) 1| ≤ (A p) 0 ∧
        ‖toPlane (r j - v) - p‖ ≤ (m : ℝ) := by
    intro r hr hcut hfin j
    obtain ⟨j', -, hgood, hdist⟩ := ray_vertex_near_cone_of_ncard_bad hr A hcut hfin j
    exact ⟨toPlane (r j' - v), hgood, by rw [← dist_eq_norm]; exact hdist⟩
  by_cases hmem : g i ∈ Set.range L ∪ Set.range U
  · rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨p, hp, hd⟩ := hnear hL hcutL hfinL j
      exact ⟨p, hp, by rw [← hj]; linarith⟩
    · obtain ⟨p, hp, hd⟩ := hnear hU hcutU hfinU j
      exact ⟨p, hp, by rw [← hj]; linarith⟩
  · have hright : Planar.IsRightOf (Planar.lineOfRays L U) (g i) := by
      rcases hsect with hcL | hcU | hccw
      · exact absurd (Or.inl ⟨i, by rw [eq_of_coalesce_of_mem_rays hω hg hL hcL]⟩) hmem
      · exact absurd (Or.inr ⟨i, by rw [eq_of_coalesce_of_mem_rays hω hg hU hcU]⟩) hmem
      · exact endsCCW_isRightOf_lineOfRays hω hL hU hg hLU hccw hmem
    by_contra hno
    have hfar : ∀ p : Plane, c * |(A p) 1| ≤ (A p) 0 →
        (m : ℝ) + 1 < ‖toPlane (g i - v) - p‖ := fun p hp =>
      not_le.mp fun hle => hno ⟨p, hp, hle⟩
    obtain ⟨s₀, s₁, h₀, h₁, hdot, hd⟩ := exists_stair_direction A
    have hcabs : |c| ≤ 1 := abs_le.mpr ⟨hc.1.le, hc.2.le⟩
    have hray := isRay_stairRay (z := g i) h₀ h₁ hdot
    have hnot := stair_not_near_cone A hcabs h₀ h₁ hd hfar
    have hLr := Glue.isRay_planar hω.1 hL.2
    have hUr := Glue.isRay_planar hω.1 hU.2
    have hroot : U 0 = L 0 := hU.1.trans hL.1.symm
    have htree := Glue.treeLike_of_mem_rays hω.2.2 hL hU
    have hne : L ≠ U := by
      intro he
      apply hLU
      subst U
      exact ⟨0, 0, fun k => by simp⟩
    have hdisjL : Disjoint (range (stairRay (g i) s₀ s₁)) (range L) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨j, hj⟩
      obtain ⟨p, hp, hd'⟩ := hnear hL hcutL hfinL j
      have := hnot k p hp
      rw [hj] at hd'
      linarith
    have hdisjU : Disjoint (range (stairRay (g i) s₀ s₁)) (range U) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨j, hj⟩
      obtain ⟨p, hp, hd'⟩ := hnear hU hcutU hfinU j
      have := hnot k p hp
      rw [hj] at hd'
      linarith
    have hends := (endsCCW_iff_isRightOf_of_disjoint hLr hUr hray hroot htree hne hdisjL
      hdisjU).mpr (by rw [stairRay_zero]; exact hright)
    exact hwest _ (stair_west_bound A hd (g i)) hends

end AhlbergHoffman.A2.PartB.Late
