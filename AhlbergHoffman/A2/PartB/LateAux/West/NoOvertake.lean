/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Dir
/-!
# No overtaking: the angular order of ends is stable along rays

Let `A` be a rotation, `E` a lattice ray eventually in an open `A`-west cone and `γ₁, γ₂` lattice
rays eventually outside a strictly larger open west cone, eventually vertex-disjoint. If the ends
`E, γ₁, γ₂` are in counterclockwise order, then the angle from `A`-west of every accumulation
direction of `γ₁` is at most the supremum of those of `γ₂` (`no_overtake`), and the angle of every
accumulation direction of `γ₂` is at least the infimum of those of `γ₁` (`no_overtake_mirror`).
-/
@[expose] public section
open Filter Set Complex Real
open scoped Topology
namespace AhlbergHoffman.A2.PartB
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.Late

/-- At large scales, the last visit of `γ₁` is clockwise of the last visit of `γ₂`, in the frame
where west is the cut. -/
theorem ends_order {w : ℂ} (hw : w ≠ 0) {E γ₁ γ₂ : ℕ → ℤ × ℤ} {e₁ e₂ : ℝ} (h12 : e₁ < e₂)
    (hE : ∀ᶠ k in atTop, π - e₁ < |psi w (E k)|)
    (h₁ : ∀ᶠ k in atTop, |psi w (γ₁ k)| ≤ π - e₂) (h₂ : ∀ᶠ k in atTop, |psi w (γ₂ k)| ≤ π - e₂)
    (hccw : EndsCCW E γ₁ γ₂) :
    ∀ᶠ n : ℕ in atTop, ∃ k₁ k₂ : ℕ, IsLastVisit γ₁ n k₁ ∧ IsLastVisit γ₂ n k₂ ∧
      psi w (γ₁ k₁) < psi w (γ₂ k₂) ∧ |psi w (γ₁ k₁)| ≤ π - e₂ ∧ |psi w (γ₂ k₂)| ≤ π - e₂ := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hE.and (h₁.and h₂))
  obtain ⟨NE, hNE⟩ := exists_forall_lastVisit_ge E K
  obtain ⟨N1, hN1⟩ := exists_forall_lastVisit_ge γ₁ K
  obtain ⟨N2, hN2⟩ := exists_forall_lastVisit_ge γ₂ K
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hccw
  filter_upwards [eventually_ge_atTop (N0 + NE + N1 + N2)] with n hn
  obtain ⟨k1, k2, k3, l1, l2, l3, hc⟩ := hN0 n (by omega)
  have i1 := hNE n (by omega) k1 l1
  have i2 := hN1 n (by omega) k2 l2
  have i3 := hN2 n (by omega) k3 l3
  have hc' := ArgCCW.rot_scale hc hw one_pos one_pos one_pos
  simp only [Complex.ofReal_one, one_mul] at hc'
  obtain ⟨-, -, -, hcc⟩ := hc'
  change (psi w (E k1) < psi w (γ₁ k2) ∧ psi w (γ₁ k2) < psi w (γ₂ k3)) ∨
    (psi w (γ₁ k2) < psi w (γ₂ k3) ∧ psi w (γ₂ k3) < psi w (E k1)) ∨
    (psi w (γ₂ k3) < psi w (E k1) ∧ psi w (E k1) < psi w (γ₁ k2)) at hcc
  have a1 := (hK k1 i1).1
  have a2 := (hK k2 i2).2.1
  have a3 := (hK k3 i3).2.2
  refine ⟨k2, k3, l2, l3, ?_, a2, a3⟩
  rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h1
  · exfalso
    have b2 := abs_le.mp a2
    have b3 := abs_le.mp a3
    have : |psi w (E k1)| < π - e₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- **Mirror of the no-overtaking lemma.** -/
theorem no_overtake_mirror {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') {γ₁ γ₂ E : ℕ → ℤ × ℤ}
    (hγ₁ : Planar.IsRay Planar.squareLattice γ₁) (hγ₂ : Planar.IsRay Planar.squareLattice γ₂)
    (hE : Planar.IsRay Planar.squareLattice E)
    (hdis : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → γ₁ j ≠ γ₂ k)
    (hEc : ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)))
    (h₁c : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (γ₁ k)))
    (h₂c : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (γ₂ k)))
    (hccw : EndsCCW E γ₁ γ₂) :
    ∀ u ∈ dir γ₂, sInf (angW A '' dir γ₁) ≤ angW A u := by
  intro u hu
  by_contra hlt
  push Not at hlt
  have hp := Real.pi_pos
  have hτ'0 : 0 < τ' := hτ.trans hττ'
  set w := rotW A with hwdef
  have hw1 : ‖w‖ = 1 := norm_rotW A
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw1; simp at hw1
  set e₁ := Real.arctan τ with he₁def
  set e' := Real.arctan τ' with he'def
  have he₁0 : 0 < e₁ := Real.arctan_pos.mpr hτ
  have he₁e' : e₁ < e' := Real.arctan_strictMono hττ'
  have he'π : e' < π / 2 := Real.arctan_lt_pi_div_two τ'
  set e₂ := (e₁ + e') / 2 with he₂def
  have h12 : e₁ < e₂ := by linarith
  have h2e' : e₂ < e' := by linarith
  set a₁ := sInf (angW A '' dir γ₁) with ha₁
  have hbdd : BddBelow (angW A '' dir γ₁) := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact (angW_pos A v).le⟩
  set d := a₁ - angW A u with hd
  have hd0 : 0 < d := by linarith
  have hunot : ¬ InWestCone A τ' u := dir_not_cone A h₂c hu
  have huslit : toC (A u) ∈ slitPlane := toC_mem_slit hu.1 hτ'0 hunot
  set θ₂ := (toC (A u)).arg with hθ₂
  have hθ₂a : angW A u = θ₂ + π := rfl
  have hθ₂1 : -π + e' ≤ θ₂ := by
    by_contra hcon
    push Not at hcon
    have hneg := Complex.neg_pi_lt_arg (toC (A u))
    have : π - e' < |(toC (A u)).arg| := by
      rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨h1, h2⟩ := cone_of_abs_arg_gt hτ'0 this
    exact hunot (by simpa [InWestCone, toC] using h2)
  set r := min 1 (min (d / 2) (θ₂ + π - e₂)) with hr
  have hr0 : 0 < r := lt_min one_pos (lt_min (by linarith) (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ θ₂ + π - e₂ := (min_le_right _ _).trans (min_le_right _ _)
  set α := a₁ - π - d / 4 with hα
  have hg1 : -π + e₂ ≤ θ₂ - r := by linarith
  have hg2 : θ₂ + r ≤ α := by linarith
  have hlow : ∀ v ∈ dir γ₁, a₁ ≤ angW A v := fun v hv => csInf_le hbdd ⟨v, hv, rfl⟩
  have hw₁ : ∀ᶠ k in atTop, |psi w (γ₁ k)| ≤ π - e₂ := by
    filter_upwards [h₁c] with k hk
    exact (abs_psi_le_of_not_inWestCone A hdet hτ'0 hk).trans (by linarith)
  have hw₂ : ∀ᶠ k in atTop, |psi w (γ₂ k)| ≤ π - e₂ := by
    filter_upwards [h₂c] with k hk
    exact (abs_psi_le_of_not_inWestCone A hdet hτ'0 hk).trans (by linarith)
  have hUc : ∀ᶠ k in atTop, α < psi w (γ₁ k) ∧ psi w (γ₁ k) ≤ π - e₂ := by
    have hlow' := eventually_arg_mem hγ₁.injective A hdet (α := α) (β := π + 1) (by
      intro v hv
      refine ⟨toC_mem_slit hv.1 hτ'0 (dir_not_cone A h₁c hv), ?_, ?_⟩
      · have := hlow v hv
        have h3 : angW A v = (toC (A v)).arg + π := rfl
        linarith
      · linarith [(arg_toC_mem_Ioc A v).2])
    filter_upwards [hlow', hw₁] with k h1 h2
    exact ⟨h1.1, (abs_le.mp h2).2⟩
  have hLc : ∀ᶠ k in atTop, -π + e₂ ≤ psi w (γ₂ k) ∧ psi w (γ₂ k) ≤ π - e₂ := by
    filter_upwards [hw₂] with k hk
    have := abs_le.mp hk
    exact ⟨by linarith [this.1], this.2⟩
  have hWc : ∀ᶠ k in atTop, π - e₁ < |psi w (E k)| := by
    filter_upwards [hEc] with k hk
    exact abs_psi_gt_of_inWestCone A hdet hτ hk
  have hLq : ∃ᶠ k in atTop, (θ₂ - r) + ((θ₂ + r) - (θ₂ - r)) / 4 < psi w (γ₂ k) ∧
      psi w (γ₂ k) < (θ₂ + r) - ((θ₂ + r) - (θ₂ - r)) / 4 := by
    refine (frequently_arg_near A hdet hu huslit (α := θ₂ - r / 2) (β := θ₂ + r / 2)
      (by linarith) (by linarith)).mono fun k hk => ?_
    have h1 : θ₂ - r / 2 < psi w (γ₂ k) := hk.1
    have h2 : psi w (γ₂ k) < θ₂ + r / 2 := hk.2
    constructor <;> linarith
  have hord := ends_order hw0 h12 hWc hw₁ hw₂ (hccw)
  refine false_of_frame hw1 he₁0 h12 hg1 (by linarith) hg2 (by linarith) hγ₁ hγ₂ hE hWc hUc hLc hLq
    (by obtain ⟨K, hK⟩ := hdis; exact ⟨K, fun k j hk hj h => hK j k hj hk h.symm⟩) ?_
  filter_upwards [hord] with n hn
  obtain ⟨k₁, k₂, l₁, l₂, h, -, -⟩ := hn
  exact ⟨k₁, k₂, l₁, l₂, h⟩

/-- **No overtaking.** -/
theorem no_overtake {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') {γ₁ γ₂ E : ℕ → ℤ × ℤ}
    (hγ₁ : Planar.IsRay Planar.squareLattice γ₁) (hγ₂ : Planar.IsRay Planar.squareLattice γ₂)
    (hE : Planar.IsRay Planar.squareLattice E)
    (hdis : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → γ₁ j ≠ γ₂ k)
    (hEc : ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)))
    (h₁c : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (γ₁ k)))
    (h₂c : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (γ₂ k)))
    (hccw : EndsCCW E γ₁ γ₂) :
    ∀ u ∈ dir γ₁, angW A u ≤ sSup (angW A '' dir γ₂) := by
  intro u hu
  by_contra hlt
  push Not at hlt
  have hp := Real.pi_pos
  have hτ'0 : 0 < τ' := hτ.trans hττ'
  set w := rotW A with hwdef
  have hw1 : ‖w‖ = 1 := norm_rotW A
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw1; simp at hw1
  set e₁ := Real.arctan τ with he₁def
  set e' := Real.arctan τ' with he'def
  have he₁0 : 0 < e₁ := Real.arctan_pos.mpr hτ
  have he₁e' : e₁ < e' := Real.arctan_strictMono hττ'
  have he'π : e' < π / 2 := Real.arctan_lt_pi_div_two τ'
  set e₂ := (e₁ + e') / 2 with he₂def
  have h12 : e₁ < e₂ := by linarith
  have h2e' : e₂ < e' := by linarith
  set b := sSup (angW A '' dir γ₂) with hb
  have hbdd : BddAbove (angW A '' dir γ₂) :=
    ⟨2 * π, by rintro _ ⟨v, -, rfl⟩; exact angW_le A v⟩
  set d := angW A u - b with hd
  have hd0 : 0 < d := by linarith
  have hunot : ¬ InWestCone A τ' u := dir_not_cone A h₁c hu
  have huslit : toC (A u) ∈ slitPlane := toC_mem_slit hu.1 hτ'0 hunot
  set θ₁ := (toC (A u)).arg with hθ₁
  have hθ₁a : angW A u = θ₁ + π := rfl
  have hθ₁1 : θ₁ ≤ π - e' := by
    by_contra hcon
    push Not at hcon
    have hle := Complex.arg_le_pi (toC (A u))
    have : π - e' < |(toC (A u)).arg| := by
      rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨h1, h2⟩ := cone_of_abs_arg_gt hτ'0 this
    exact hunot (by simpa [InWestCone, toC] using h2)
  set r := min 1 (min (d / 2) (π - e₂ - θ₁)) with hr
  have hr0 : 0 < r := lt_min one_pos (lt_min (by linarith) (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ π - e₂ - θ₁ := (min_le_right _ _).trans (min_le_right _ _)
  set α := π - b - d / 4 with hα
  have hg1 : -π + e₂ ≤ -θ₁ - r := by linarith
  have hg2 : -θ₁ + r ≤ α := by linarith
  have hup : ∀ v ∈ dir γ₂, angW A v ≤ b := fun v hv => le_csSup hbdd ⟨v, hv, rfl⟩
  have hw₁ : ∀ᶠ k in atTop, |psi w (γ₁ k)| ≤ π - e₂ := by
    filter_upwards [h₁c] with k hk
    exact (abs_psi_le_of_not_inWestCone A hdet hτ'0 hk).trans (by linarith)
  have hw₂ : ∀ᶠ k in atTop, |psi w (γ₂ k)| ≤ π - e₂ := by
    filter_upwards [h₂c] with k hk
    exact (abs_psi_le_of_not_inWestCone A hdet hτ'0 hk).trans (by linarith)
  have hUc : ∀ᶠ k in atTop, -(π - e₂) ≤ psi w (γ₂ k) ∧ psi w (γ₂ k) < -α := by
    have hup' := eventually_arg_mem hγ₂.injective A hdet (α := -π - 1) (β := b - π + d / 4) (by
      intro v hv
      refine ⟨toC_mem_slit hv.1 hτ'0 (dir_not_cone A h₂c hv), ?_, ?_⟩
      · linarith [(arg_toC_mem_Ioc A v).1]
      · have := hup v hv
        have h3 : angW A v = (toC (A v)).arg + π := rfl
        linarith)
    filter_upwards [hup', hw₂] with k h1 h2
    refine ⟨by linarith [(abs_le.mp h2).1], ?_⟩
    have : psi w (γ₂ k) < b - π + d / 4 := h1.2
    linarith
  have hLc : ∀ᶠ k in atTop, |psi w (γ₁ k)| ≤ π - e₂ := hw₁
  have hWc : ∀ᶠ k in atTop, π - e₁ < |psi w (E k)| := by
    filter_upwards [hEc] with k hk
    exact abs_psi_gt_of_inWestCone A hdet hτ hk
  have hLq : ∃ᶠ k in atTop, -(-θ₁ + r) + ((-θ₁ + r) - (-θ₁ - r)) / 4 < psi w (γ₁ k) ∧
      psi w (γ₁ k) < -(-θ₁ - r) - ((-θ₁ + r) - (-θ₁ - r)) / 4 := by
    refine (frequently_arg_near A hdet hu huslit (α := θ₁ - r / 2) (β := θ₁ + r / 2)
      (by linarith) (by linarith)).mono fun k hk => ?_
    have h1 : θ₁ - r / 2 < psi w (γ₁ k) := hk.1
    have h2 : psi w (γ₁ k) < θ₁ + r / 2 := hk.2
    constructor <;> linarith
  have hord := ends_order hw0 h12 hWc hw₁ hw₂ hccw
  refine false_of_frame_refl hw1 he₁0 h12 hg1 (by linarith) hg2 (by linarith) hγ₂ hγ₁ hE hWc hUc
    hLc hLq ?_ ?_
  · obtain ⟨K, hK⟩ := hdis
    exact ⟨K, fun k j hk hj h => hK k j hk hj h⟩
  · filter_upwards [hord] with n hn
    obtain ⟨k₁, k₂, l₁, l₂, h, -, h3⟩ := hn
    refine ⟨k₂, k₁, l₂, l₁, h, ?_⟩
    intro hpi
    rw [hpi, abs_of_pos hp] at h3
    linarith

end AhlbergHoffman.A2.PartB
