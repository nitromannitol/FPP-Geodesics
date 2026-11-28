/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux2

/-!
# Selector helpers 5: directions of confined upper arms (topic `Selector`, P2-13)

The accumulation directions of a path in the upper cone `Q⁺(0, H)` lie in the closed cone
`{u : s_J |⟪e₁, u⟫| ≤ ⟪e₂, u⟫}`, hence in the open upper half-plane (they are unit vectors).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem dir_mem_cone (J : Chart μ D₀) {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {H : ℝ}
    (hcone : ∀ n, toPlane (g n) ∈ upperCone J 0 H) {u : Plane} (hu : u ∈ dir g) :
    J.s * |inner ℝ J.F.e₁ u| ≤ inner ℝ J.F.e₂ u := by
  have hnorm : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hfin : {z : ℤ × ℤ | ¬ b ≤ ‖toPlane z‖}.Finite := by
      refine (Set.finite_Icc (-(⌈b⌉ : ℤ), -(⌈b⌉ : ℤ)) (⌈b⌉, ⌈b⌉)).subset ?_
      intro z hz
      simp only [mem_ofPred_eq, not_le] at hz
      have h0 : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
        have := PiLp.norm_apply_le (toPlane z) 0
        simpa [toPlane] using this
      have h1 : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
        have := PiLp.norm_apply_le (toPlane z) 1
        simpa [toPlane] using this
      have hc : b ≤ (⌈b⌉ : ℝ) := Nat.le_ceil b |> fun _ => Int.le_ceil b
      have a1 : |z.1| ≤ ⌈b⌉ := by
        have : |(z.1 : ℝ)| ≤ (⌈b⌉ : ℝ) := by linarith
        exact_mod_cast this
      have a2 : |z.2| ≤ ⌈b⌉ := by
        have : |(z.2 : ℝ)| ≤ (⌈b⌉ : ℝ) := by linarith
        exact_mod_cast this
      rw [abs_le] at a1 a2
      simp only [Set.mem_Icc, Prod.le_def]
      omega
    exact hg.eventually (Filter.eventually_cofinite.2 hfin)
  have ht : Tendsto (fun n => ‖toPlane (g n)‖⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnorm
  set φ : Plane → ℝ := fun v => J.s * |inner ℝ J.F.e₁ v| - inner ℝ J.F.e₂ v with hφ
  have hcont : Continuous φ := by
    simp only [hφ]; fun_prop
  have key : ∀ ε > 0, φ u ≤ ε := by
    intro ε hε
    have hev : ∀ᶠ n in atTop, φ (unitDir (g n)) ≤ ε := by
      have h1 : ∀ᶠ n in atTop, |H| * ‖toPlane (g n)‖⁻¹ ≤ ε := by
        have := (ht.const_mul |H|).eventually (gt_mem_nhds (show |H| * 0 < ε by simpa using hε))
        filter_upwards [this] with n hn using hn.le
      filter_upwards [h1] with n hn
      have hc := hcone n
      rw [mem_upperCone] at hc
      simp only [Shape.toPlane_zero, sub_zero] at hc
      have : φ (unitDir (g n)) = ‖toPlane (g n)‖⁻¹ * (J.s * |inner ℝ J.F.e₁ (toPlane (g n))| -
          inner ℝ J.F.e₂ (toPlane (g n))) := by
        simp only [hφ, unitDir, inner_smul_right, abs_mul, abs_inv, abs_norm]
        ring
      rw [this]
      have hpos : 0 ≤ ‖toPlane (g n)‖⁻¹ := by positivity
      calc _ ≤ ‖toPlane (g n)‖⁻¹ * H := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ ≤ |H| * ‖toPlane (g n)‖⁻¹ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self H) hpos
        _ ≤ ε := hn
    exact (isClosed_le hcont continuous_const).mem_of_mapClusterPt hu.2 hev
  have : φ u ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using key ε hε
  simp only [hφ] at this
  linarith

theorem dir_pos (J : Chart μ D₀) {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {H : ℝ}
    (hcone : ∀ n, toPlane (g n) ∈ upperCone J 0 H) {u : Plane} (hu : u ∈ dir g) :
    0 < inner ℝ J.F.e₂ u := by
  have h := dir_mem_cone J hg hcone hu
  have hn : ‖u‖ = 1 := hu.1
  by_contra hle
  push Not at hle
  have h1 : inner ℝ J.F.e₂ u = 0 := le_antisymm hle ((mul_nonneg J.s_pos.le (abs_nonneg _)).trans h)
  have h2 : inner ℝ J.F.e₁ u = 0 := by
    have h3 : J.s * |inner ℝ J.F.e₁ u| ≤ 0 := by rw [h1] at h; exact h
    have h4 : |inner ℝ J.F.e₁ u| ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [J.s_pos]
    exact abs_nonpos_iff.1 h4
  have := LabelBudget.frame_expand J.F u
  rw [h1, h2] at this
  simp at this
  rw [this] at hn
  simp at hn

end AhlbergHoffman.Bigeo.Part2
