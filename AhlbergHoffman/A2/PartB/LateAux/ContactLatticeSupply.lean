/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Planar.DigitalWest
public import AhlbergHoffman.A2.PartB.LateAux.ContactCoreUpper
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyRefl
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2TestRays

/-!
# Auxiliary lattice rays for contact extraction

The digital west ray has finite intersection with each eastward boundary,
and the band-avoidance hypothesis makes it disjoint from the witness.
Reflecting the frame turns a lower auxiliary ray into an upper one. The
lower auxiliary-ray construction is an explicit input until its proof is merged.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

/-- The digital west ray is disjoint from the witness and meets each
eastward boundary in only finitely many vertices. -/
theorem exists_digital_west_ray_for_contact
    {L U g : ℕ → ℤ × ℤ} (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0)
    (hP : ∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) :
    ∃ S : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice S ∧ S 0 = 0 ∧
      dir S = {A.symm (EuclideanSpace.single 0 (-1))} ∧
      (range S ∩ range L).Finite ∧ (range S ∩ range U).Finite ∧
      Disjoint (range g) (range S) ∧
      ∀ k, (A (toPlane (S k))) 0 ≤ 1 ∧ |(A (toPlane (S k))) 1| ≤ 3 / 2 := by
  obtain ⟨S, hS, hS0, hSd, hband⟩ := exists_digital_west_ray A 0
  have hzero : A (toPlane (0 : ℤ × ℤ)) = 0 := by
    rw [show toPlane (0 : ℤ × ℤ) = 0 by ext k; fin_cases k <;> simp [toPlane], map_zero]
  have hband' : ∀ k, (A (toPlane (S k))) 0 ≤ 1 ∧
      |(A (toPlane (S k))) 1| ≤ 3 / 2 := by
    simpa only [hzero, PiLp.zero_apply, zero_add, sub_zero] using hband
  have hwest : (A (A.symm (EuclideanSpace.single 0 (-1)))) 0 = -1 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hfin : ∀ f : ℕ → ℤ × ℤ, (∀ u ∈ dir f, 0 ≤ (A u) 0) →
      (range S ∩ range f).Finite := by
    intro f hf
    rw [inter_comm]
    exact PartA.finite_range_inter_of_singleton_dir hS hSd (fun hm => by
      have := hf _ hm
      rw [hwest] at this
      norm_num at this)
  refine ⟨S, hS, hS0, hSd, hfin L hLd, hfin U hUd, ?_, hband'⟩
  refine disjoint_left.mpr ?_
  rintro z ⟨i, rfl⟩ ⟨k, hk⟩
  have hb := hband' k
  rw [hk] at hb
  have hp := hP i (hb.1.trans (by norm_num))
  linarith only [hp, hb.2]

/-- The northwest auxiliary ray is obtained from the southwest construction
by reflecting the frame. This use of reflection does not require a determinant premise. -/
theorem exists_turned_upper_ray_of_lower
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
    {U : ℕ → ℤ × ℤ} (hU : Planar.IsRay Planar.squareLattice U)
    (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    {v : ℤ × ℤ}
    (hΓ : ∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
      3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|) :
    ∃ r : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice r ∧ r 0 = v ∧
      (∃ d : Plane, dir r = {d} ∧ (A d) 0 < 0 ∧ 0 < (A d) 1) ∧
      Disjoint (range r) (range U) ∧
      ∀ k, (A (toPlane v)) 1 - 3 / 2 ≤ (A (toPlane (r k))) 1 := by
  let B := A.trans reflIso
  have hB0 : ∀ p : Plane, (B p) 0 = (A p) 0 :=
    fun p => reflIso_apply_zero (A p)
  have hB1 : ∀ p : Plane, (B p) 1 = -(A p) 1 :=
    fun p => reflIso_apply_one (A p)
  obtain ⟨r, hr, hr0, ⟨d, hrd, hd0, hd1⟩, hrU, hheight⟩ :=
    hturn hU B (fun u hu => by
      rw [hB0, hB1]
      exact ⟨(hUd u hu).1, neg_nonpos.mpr (hUd u hu).2⟩)
      (v := v) (fun k hk => by
        rw [hB0, hB0] at hk
        have := hΓ k hk
        rw [hB1, hB1, show -(A (toPlane (U k))) 1 - -(A (toPlane v)) 1 =
          -((A (toPlane (U k))) 1 - (A (toPlane v)) 1) by ring, abs_neg]
        exact this)
  refine ⟨r, hr, hr0, ⟨d, hrd, ?_, ?_⟩, hrU, ?_⟩
  · rwa [hB0] at hd0
  · rw [hB1] at hd1
    linarith only [hd1]
  · intro k
    have hh := hheight k
    rw [hB1, hB1] at hh
    linarith only [hh]

end AhlbergHoffman.A2.PartB.Late
