/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeSupply
public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeUpperConfine

/-!
# Upper lattice contact with sector confinement

The sole additional input is the exact lower turned-ray construction
specified in task B04Lc. No confinement premise is assumed.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

/-- The upper lattice contact, conditional only on the separately assigned
turned-ray construction. -/
theorem exists_contact_upper_lattice_of_turned_ray
    (hturn : ∀ {L : ℕ → ℤ × ℤ}, Planar.IsRay Planar.squareLattice L →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane),
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) →
      ∀ {v : ℤ × ℤ},
      (∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|) →
      ∃ r : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice r ∧ r 0 = v ∧
        (∃ d : Plane, dir r = {d} ∧ (A d) 0 < 0 ∧ (A d) 1 < 0) ∧
        Disjoint (range r) (range L) ∧
        ∀ k, (A (toPlane (r k))) 1 ≤ (A (toPlane v)) 1 + 3 / 2)
    {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} (hL : L ∈ rays ω 0) (hU : U ∈ rays ω 0)
    (hLU : ¬ Coalesce L U) {v : ℤ × ℤ} (hg : g ∈ rays ω v)
    (hsect : EndsIcc L U g) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hrot : dir U = planeRot '' dir L)
    (hv : 10 ≤ (A (toPlane v)) 1)
    (hΓ : ∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
      3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|)
    (hP : ∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) :
    ∃ i k, g i = U k ∧ ∀ j, i ≤ j → InSector L U (g j) := by
  classical
  by_cases hc : Coalesce g U
  · obtain ⟨i, k, htail⟩ := hc
    refine ⟨i, k, by simpa only [Nat.add_zero] using htail 0, fun j hij => ?_⟩
    exact Or.inr (Or.inl ⟨k + (j - i), (htail (j - i)).symm.trans
      (by rw [Nat.add_sub_of_le hij])⟩)
  have hLr := Glue.isRay_planar hω.1 hL.2
  have hUr := Glue.isRay_planar hω.1 hU.2
  have hgr := Glue.isRay_planar hω.1 hg.2
  obtain ⟨S, hS, hS0, hSd, hSL, hSU, hgS, hband⟩ :=
    exists_digital_west_ray_for_contact A (fun u hu => (hLd u hu).1)
      (fun u hu => (hUd u hu).1) hP
  obtain ⟨r, hr, hr0, ⟨d, hrd, hd0, hd1⟩, hrU, hheight⟩ :=
    exists_turned_upper_ray_of_lower hturn hUr A hUd hΓ
  have hrS : Disjoint (range r) (range S) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨p, rfl⟩ ⟨q, hq⟩
    have hb := (hband q).2
    rw [hq] at hb
    have hh := hheight p
    have hhi := (abs_le.mp hb).2
    linarith only [hv, hh, hhi]
  have hne : L ≠ U := fun he => hLU ⟨0, 0, fun n => by simp only [he, Nat.zero_add]⟩
  have hLUfin : (range L ∩ range U).Finite :=
    PartA.finite_inter_of_treeLike_ne (Glue.treeLike_of_mem_rays hω.2.2 hL hU)
      (hL.1.trans hU.1.symm) hne
  have hLUS : EndsCCW L U S :=
    endsCCW_southeast_northeast_west hdet hS hLr hUr hSL hLUfin hSU hSd hLd hUd hrot
  have hSgU : EndsCCW S g U := by
    have hUSg : EndsCCW U S g := by
      rcases hsect with hgL | hgU | hLgU
      · exact (endsCCW_congr_right (PartA.coalesce_symmetric hgL)).mp hLUS.rotate
      · exact False.elim (hc hgU)
      · exact PartA.endsCCW_trans hLUS.rotate hLgU.rotate.rotate
    exact hUSg.rotate
  have hUrS : EndsCCW U r S :=
    endsCCW_northeast_northwest_west hdet hUr hr hS hrU.symm hrS
      (by rw [inter_comm]; exact hSU) hSd hrd hd0 hd1 hUd
  obtain ⟨s, c, hsc, hcut⟩ := exists_last_boundary_contact_with_west hUr
    (hU.1.trans hS0.symm) hSU
  obtain ⟨t, a, hca, hta⟩ := exists_contact_after_west_cut_upper hUr hS hgr hr
    (hg.1.trans hr0.symm) hSgU hUrS hgS hrU hrS hsc hcut
  have hca' : c < a := by
    by_contra h
    have hac : a = c := by omega
    rw [hac] at hta
    exact disjoint_left.mp hgS ⟨t, rfl⟩ ⟨s, hsc.trans hta.symm⟩
  obtain ⟨i, k, hck, hik, hlast⟩ := exists_last_contact_beyond_avoided_vertex hω hg hU hc
    hgS ⟨s, hsc⟩ hca' hta
  exact ⟨i, k, hik, inSector_after_last_upper_contact hω hL hU hLU hg hsect hS hgS hSgU
    hsc hck hcut hik hlast⟩

end AhlbergHoffman.A2.PartB.Late
