/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.Step2
public import AhlbergHoffman.A2.Core.Ends

/-!
# Step 2 of the west-ray lemma

If `L`, `U` have accumulation directions in the closed lower and upper `A`-quadrants and a lattice
ray `h` escaping to the `A`-west is strictly counterclockwise between them (`EndsCCW L h U`), then
east is an accumulation direction of both `L` and `U`; with `dir U = planeRot '' dir L` south is
one of `L`.
-/

@[expose] public section

open Filter Set Complex

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem sub_of_lower {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) (him : z.im ≤ 0) {η : ℝ}
    (hη : 0 < η) : z ∈ slitPlane ∧ -(Real.pi / 2) - η < z.arg ∧ z.arg < η := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    apply hz
    exact Complex.ext (by simpa using le_antisymm hcon.1 hre) (by simpa using hcon.2)
  · have := Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hre)
    linarith
  · by_contra hge
    push Not at hge
    have h0 : 0 ≤ z.arg := by linarith
    have h1 : 0 ≤ z.im := Complex.arg_nonneg_iff.mp h0
    have h2 : z.im = 0 := le_antisymm him h1
    have : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre, h2⟩
    linarith

theorem sub_of_upper {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) (him : 0 ≤ z.im) {η : ℝ}
    (hη : 0 < η) : z ∈ slitPlane ∧ -η < z.arg ∧ z.arg < Real.pi / 2 + η := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    apply hz
    exact Complex.ext (by simpa using le_antisymm hcon.1 hre) (by simpa using hcon.2)
  · have := Complex.arg_nonneg_iff.mpr him
    linarith
  · have := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre)
    linarith

theorem toC_A_ne_zero (A : Plane ≃ₗᵢ[ℝ] Plane) {u : Plane} (hu : ‖u‖ = 1) : toC (A u) ≠ 0 := by
  intro h
  have := norm_toC (A u)
  rw [h, A.norm_map, hu] at this
  simp at this

/-- East is an accumulation direction of both `L` and `U` when a west ray is between them. -/
theorem east_mem_dir_of_endsCCW {L U h : ℕ → ℤ × ℤ} (hL : Function.Injective L)
    (hU : Function.Injective U) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hwestb : ∃ B κ : ℝ, 0 < κ ∧ ∀ k, (A (toPlane (h k))) 0 + |(A (toPlane (h k))) 1| ≤ B - κ * k)
    (hE : EndsCCW L h U) :
    A.symm (EuclideanSpace.single 0 1) ∈ dir L ∧ A.symm (EuclideanSpace.single 0 1) ∈ dir U := by
  have hp := Real.pi_pos
  obtain ⟨B, κ, hκ, hB⟩ := hwestb
  -- the key estimate for every small `η`
  have key : ∀ η : ℝ, 0 < η → η < Real.pi / 6 → ∀ K : ℕ, ∃ k1 ≥ K, ∃ k3 ≥ K,
      |(rotW A * cc (L k1)).arg| < η ∧ rotW A * cc (L k1) ≠ 0 ∧
      |(rotW A * cc (U k3)).arg| < η ∧ rotW A * cc (U k3) ≠ 0 := by
    intro η hη hη6 K
    have sL := eventually_arg_mem hL A hdet (α := -(Real.pi / 2) - η) (β := η) (by
      intro u hu
      have hu1 := (hLd u hu)
      exact sub_of_lower (toC_A_ne_zero A hu.1) hu1.1 hu1.2 hη)
    have sU := eventually_arg_mem hU A hdet (α := -η) (β := Real.pi / 2 + η) (by
      intro u hu
      have hu1 := (hUd u hu)
      exact sub_of_upper (toC_A_ne_zero A hu.1) hu1.1 hu1.2 hη)
    obtain ⟨KL, hKL⟩ := eventually_atTop.mp sL
    obtain ⟨KU, hKU⟩ := eventually_atTop.mp sU
    obtain ⟨N1, hN1⟩ := exists_forall_lastVisit_ge L (max K (max KL KU))
    obtain ⟨N3, hN3⟩ := exists_forall_lastVisit_ge U (max K (max KL KU))
    obtain ⟨N2, hN2⟩ := exists_forall_lastVisit_ge h ⌈B / κ⌉₊
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hE
    obtain ⟨k1, k2, k3, l1, l2, l3, hc⟩ := hN0 (max N0 (max N1 (max N2 N3))) (le_max_left _ _)
    have i1 := hN1 _ (le_trans (le_max_left _ _) (le_max_right _ _)) k1 l1
    have i2 := hN2 _ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) k2 l2
    have i3 := hN3 _ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) k3 l3
    have hw : rotW A ≠ 0 := rotW_ne_zero A
    have hc0 : ArgCCW (cc (L k1)) (cc (h k2)) (cc (U k3)) := hc
    have hc' := ArgCCW.rot_scale hc0 hw one_pos one_pos one_pos
    simp only [Complex.ofReal_one, one_mul] at hc'
    have hbL := hKL k1 (by omega)
    have hbU := hKU k3 (by omega)
    have hz2 : 2 * Real.pi / 3 ≤ |(rotW A * cc (h k2)).arg| := by
      apply two_pi_third_le_abs_arg hc'.2.1
      have e := toC_rot A hdet (toPlane (h k2))
      rw [toC_toPlane] at e
      have hk2 : B - κ * k2 ≤ 0 := by
        have : B / κ ≤ k2 := (Nat.le_ceil _).trans (by exact_mod_cast i2)
        rw [div_le_iff₀ hκ] at this
        linarith
      have := hB k2
      rw [← e]
      simpa [toC] using this.trans hk2
    have hlt := arg_lt_of_cone hη6 hc' ⟨hbL.1, hbL.2⟩ ⟨hbU.1, hbU.2⟩ hz2
    refine ⟨k1, ?_, k3, ?_, ?_, hc'.1, ?_, hc'.2.2.1⟩
    · omega
    · omega
    · rw [abs_lt]; constructor <;> linarith [hbU.1, hbL.2]
    · rw [abs_lt]; constructor <;> linarith [hbU.1, hbL.2]
  have mk : ∀ (g : ℕ → ℤ × ℤ), (∀ η : ℝ, 0 < η → η < Real.pi / 6 → ∀ K : ℕ, ∃ k ≥ K,
      |(rotW A * cc (g k)).arg| < η ∧ rotW A * cc (g k) ≠ 0) →
      A.symm (EuclideanSpace.single 0 1) ∈ dir g := by
    intro g hg
    apply mem_dir_of_arg_small A hdet
    intro η hη K
    obtain ⟨k, hk, h1, h2⟩ := hg (min η (Real.pi / 12)) (lt_min hη (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith)) K
    exact ⟨k, hk, lt_of_lt_of_le h1 (min_le_left _ _), h2⟩
  constructor
  · apply mk
    intro η hη hη6 K
    obtain ⟨k1, hk1, -, -, h1, h2, -⟩ := key η hη hη6 K
    exact ⟨k1, hk1, h1, h2⟩
  · apply mk
    intro η hη hη6 K
    obtain ⟨-, -, k3, hk3, -, -, h1, h2⟩ := key η hη hη6 K
    exact ⟨k3, hk3, h1, h2⟩

end AhlbergHoffman.A2.PartB.Late
