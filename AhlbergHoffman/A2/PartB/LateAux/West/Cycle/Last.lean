/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.South
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Norm
/-!
# Last visits under the end order

If a west lattice ray `h` lies counterclockwise between `L` and `U` (`EndsCCW L h U`), then at all
large scales `n` the last visit of `U` to `K_n` is clockwise of the last visit of `L`, and both
visits are late on their rays and inside the angular sectors of `L` and `U`.
-/
@[expose] public section
open Filter Set Complex
open scoped Topology
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman AhlbergHoffman.A2

theorem exists_L_range {L : ℕ → ℤ × ℤ} (hL : Function.Injective L) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1) (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) :
    ∃ K : ℕ, ∀ k, K ≤ k → -(Real.pi / 2) - Real.pi / 12 < (rotW A * cc (L k)).arg ∧
      (rotW A * cc (L k)).arg < Real.pi / 12 := by
  have hη : (0 : ℝ) < Real.pi / 12 := by have := Real.pi_pos; positivity
  exact eventually_atTop.mp (eventually_arg_mem hL A hdet (α := -(Real.pi / 2) - Real.pi / 12)
    (β := Real.pi / 12) (by
      intro u hu
      have hu1 := hLd u hu
      exact sub_of_lower (toC_A_ne_zero A hu.1) hu1.1 hu1.2 hη))

theorem exists_U_range {U : ℕ → ℤ × ℤ} (hU : Function.Injective U) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1) (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) :
    ∃ K : ℕ, ∀ k, K ≤ k → -(Real.pi / 12) < (rotW A * cc (U k)).arg ∧
      (rotW A * cc (U k)).arg < Real.pi / 2 + Real.pi / 12 := by
  have hη : (0 : ℝ) < Real.pi / 12 := by have := Real.pi_pos; positivity
  exact eventually_atTop.mp (eventually_arg_mem hU A hdet (α := -(Real.pi / 12))
    (β := Real.pi / 2 + Real.pi / 12) (by
      intro u hu
      have hu1 := hUd u hu
      exact sub_of_upper (toC_A_ne_zero A hu.1) hu1.1 hu1.2 hη))

theorem lastVisit_nrm {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g) {n k : ℕ}
    (h : IsLastVisit g n k) : nrm (g k) = n ∧ ∀ j, k < j → (n : ℤ) < nrm (g j) := by
  refine ⟨?_, h.2⟩
  have h1 := h.2 (k + 1) (Nat.lt_succ_self k)
  have h2 := nrm_adj_le (hg.adj k)
  have h3 := h.1
  change nrm (g k) ≤ n at h3
  change (n : ℤ) < nrm (g (k + 1)) at h1
  omega

theorem eventually_lastVisit_lt {L U h : ℕ → ℤ × ℤ} (hL : Function.Injective L)
    (hU : Function.Injective U) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hwestb : ∃ B κ : ℝ, 0 < κ ∧ ∀ k, (A (toPlane (h k))) 0 + |(A (toPlane (h k))) 1| ≤ B - κ * k)
    (hE : EndsCCW L h U) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ k₁ k₃ : ℕ, IsLastVisit L n k₁ ∧ IsLastVisit U n k₃ ∧ K ≤ k₁ ∧ K ≤ k₃ ∧
      -(Real.pi / 2) - Real.pi / 12 < (rotW A * cc (L k₁)).arg ∧
      (rotW A * cc (L k₁)).arg < Real.pi / 12 ∧
      -(Real.pi / 12) < (rotW A * cc (U k₃)).arg ∧
      (rotW A * cc (U k₃)).arg < Real.pi / 2 + Real.pi / 12 ∧
      (rotW A * cc (U k₃)).arg < (rotW A * cc (L k₁)).arg := by
  have hp := Real.pi_pos
  obtain ⟨B, κ, hκ, hB⟩ := hwestb
  have hη : (0 : ℝ) < Real.pi / 12 := by positivity
  have sL := eventually_arg_mem hL A hdet (α := -(Real.pi / 2) - Real.pi / 12) (β := Real.pi / 12)
    (by
      intro u hu
      have hu1 := hLd u hu
      exact sub_of_lower (toC_A_ne_zero A hu.1) hu1.1 hu1.2 hη)
  have sU := eventually_arg_mem hU A hdet (α := -(Real.pi / 12)) (β := Real.pi / 2 + Real.pi / 12)
    (by
      intro u hu
      have hu1 := hUd u hu
      exact sub_of_upper (toC_A_ne_zero A hu.1) hu1.1 hu1.2 hη)
  obtain ⟨KL, hKL⟩ := eventually_atTop.mp sL
  obtain ⟨KU, hKU⟩ := eventually_atTop.mp sU
  obtain ⟨N1, hN1⟩ := exists_forall_lastVisit_ge L (max K (max KL KU))
  obtain ⟨N3, hN3⟩ := exists_forall_lastVisit_ge U (max K (max KL KU))
  obtain ⟨N2, hN2⟩ := exists_forall_lastVisit_ge h ⌈B / κ⌉₊
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hE
  filter_upwards [eventually_ge_atTop (max N0 (max N1 (max N2 N3)))] with n hn
  obtain ⟨k1, k2, k3, l1, l2, l3, hc⟩ := hN0 n (le_trans (le_max_left _ _) hn)
  have i1 := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) k1 l1
  have i2 := hN2 n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hn) k2 l2
  have i3 := hN3 n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hn) k3 l3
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
  have hlt := arg_lt_of_cone (η := Real.pi / 12) (by linarith) hc' ⟨hbL.1, hbL.2⟩ ⟨hbU.1, hbU.2⟩ hz2
  exact ⟨k1, k3, l1, l3, by omega, by omega, hbL.1, hbL.2, hbU.1, hbU.2, hlt⟩

end AhlbergHoffman.A2.PartB.Late
