/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core.Record
public import AhlbergHoffman.A2.PartE.Route.StepAsymptotics

/-!
# Deterministic asymptotics along the return times (generic layer)

The deterministic cores of the corresponding statements of the stationary case, for an arbitrary cocycle `B`, an injective oriented line `ℓ` and a
sequence of return times:

* `tendsto_busemann_of_linear`: if `B x₀ (x₀ + z) = ρ(z) + o(|z|)` and `N_m⁻¹ W_m → v ≠ 0` with `|N_m| → ∞`, then
  `N_m⁻¹ B x₀ (W_m) → ρ(v)`;
* `tendsto_index_of_busemann`: for an additive cocycle that is `≥ 0` forward along `ℓ`, if the `ℓ`-indices of the points
  `W_{n_m}` have `n_m⁻¹ B(w_0, W_{n_m}) → L > 0` and `n_m⁻¹ W_{n_m} → v ≠ 0`, then the index differences tend to `±∞`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MarkedRecordAux

theorem tendsto_busemann_of_linear {B : Vertex → Vertex → ℝ} {ρ : Plane →L[ℝ] ℝ} {x₀ : Vertex}
    (hlin : ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
      |B x₀ (x₀ + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖)
    {N : ℕ → ℤ} (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) {W : ℕ → Vertex} {v : Plane}
    (hW : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m)) atTop (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * B x₀ (W m)) atTop (𝓝 (ρ v)) := by
  have hnorm := PartE.stepAsym_norm_tendsto hN hv hW
  have hinv : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hnpos : ∀ᶠ m : ℕ in atTop, 0 < |((N m : ℤ) : ℝ)| := hN.eventually_gt_atTop 0
  -- the main term
  have h1 : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * ρ (toPlane (W m))) atTop (𝓝 (ρ v)) := by
    have := (ρ.continuous.tendsto v).comp hW
    refine this.congr fun m => ?_
    simp
  have h2 : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * ρ (toPlane x₀)) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun m : ℕ => |((N m : ℤ) : ℝ)|⁻¹)
        (fun m => by rw [Real.norm_eq_abs, abs_inv]) hinv
    simpa using h.mul_const (ρ (toPlane x₀))
  have h3 : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * (B x₀ (W m) - ρ (toPlane (W m - x₀)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hε : 0 < δ / (2 * (‖v‖ + 2)) := by positivity
    obtain ⟨N₀, hN₀⟩ := hlin _ hε
    have hv1 : ∀ᶠ m : ℕ in atTop, ‖((N m : ℝ))⁻¹ • toPlane (W m)‖ < ‖v‖ + 1 :=
      hW.norm.eventually (gt_mem_nhds (by linarith))
    have hx1 : ∀ᶠ m : ℕ in atTop, |((N m : ℤ) : ℝ)|⁻¹ * ‖toPlane x₀‖ < 1 := by
      have : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|⁻¹ * ‖toPlane x₀‖) atTop (𝓝 0) := by
        simpa using hinv.mul_const ‖toPlane x₀‖
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hv1.and (hx1.and (hnpos.and
      (hnorm.eventually_ge_atTop (N₀ + ‖toPlane x₀‖)))))
    refine ⟨M, fun m hm => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hM m hm
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
    have hz : N₀ ≤ ‖toPlane (W m - x₀)‖ := by
      rw [PartE.stepAsym_toPlane_sub]
      have := norm_sub_norm_le (toPlane (W m)) (toPlane x₀)
      linarith [norm_sub_rev (toPlane (W m)) (toPlane x₀)]
    have hb := hN₀ (W m - x₀) hz
    rw [show x₀ + (W m - x₀) = W m by abel] at hb
    have hz' : ‖toPlane (W m - x₀)‖ ≤ ‖toPlane (W m)‖ + ‖toPlane x₀‖ := by
      rw [PartE.stepAsym_toPlane_sub]
      exact norm_sub_le _ _
    have hnorm_eq : ‖((N m : ℝ))⁻¹ • toPlane (W m)‖ = |((N m : ℤ) : ℝ)|⁻¹ * ‖toPlane (W m)‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
    calc |((N m : ℤ) : ℝ)|⁻¹ * |B x₀ (W m) - ρ (toPlane (W m - x₀))|
        ≤ |((N m : ℤ) : ℝ)|⁻¹ * (δ / (2 * (‖v‖ + 2)) * ‖toPlane (W m - x₀)‖) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (abs_nonneg _))
      _ ≤ |((N m : ℤ) : ℝ)|⁻¹ * (δ / (2 * (‖v‖ + 2)) * (‖toPlane (W m)‖ + ‖toPlane x₀‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' hε.le) (inv_nonneg.2 (abs_nonneg _))
      _ = δ / (2 * (‖v‖ + 2)) * (|((N m : ℤ) : ℝ)|⁻¹ * ‖toPlane (W m)‖ + |((N m : ℤ) : ℝ)|⁻¹ * ‖toPlane x₀‖) := by
          ring
      _ ≤ δ / (2 * (‖v‖ + 2)) * ((‖v‖ + 1) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          rw [← hnorm_eq]
          linarith
      _ < δ := by
          have h4 : 0 < ‖v‖ + 2 := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg v]
  have h4 : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * ρ (toPlane (W m - x₀))) atTop (𝓝 (ρ v)) := by
    have h5 := h1.sub h2
    rw [sub_zero] at h5
    refine h5.congr fun m => ?_
    rw [PartE.stepAsym_toPlane_sub, map_sub]
    ring
  have := h4.add h3
  simp only [add_zero] at this
  refine this.congr fun m => ?_
  ring

theorem tendsto_index_of_busemann {ℓ : ℤ → Vertex} {B : Vertex → Vertex → ℝ}
    (hadd : ∀ x y z, B x z = B x y + B y z) (hnonneg : ∀ i j : ℤ, i ≤ j → 0 ≤ B (ℓ i) (ℓ j))
    {nn : ℤ → ℤ} (hret : ∀ m : ℕ, (m : ℤ) ≤ nn (m : ℤ) ∧ nn (-(m : ℤ)) ≤ -(m : ℤ))
    {Wn : ℤ → Vertex} {J : ℤ → ℤ} (hJ : ∀ k : ℤ, ℓ (J k) = Wn k) {v : Plane} (hv : v ≠ 0) {L : ℝ}
    (hL : 0 < L)
    (hp : Tendsto (fun m : ℕ => ((nn (m : ℤ) : ℝ))⁻¹ • toPlane (Wn (nn (m : ℤ)))) atTop (𝓝 v))
    (hm : Tendsto (fun m : ℕ => ((nn (-(m : ℤ)) : ℝ))⁻¹ • toPlane (Wn (nn (-(m : ℤ))))) atTop (𝓝 v))
    (hbp : Tendsto (fun m : ℕ => ((nn (m : ℤ) : ℝ))⁻¹ * B (Wn 0) (Wn (nn (m : ℤ)))) atTop (𝓝 L))
    (hbm : Tendsto (fun m : ℕ => ((nn (-(m : ℤ)) : ℝ))⁻¹ * B (Wn 0) (Wn (nn (-(m : ℤ))))) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ => J (nn (m : ℤ)) - J 0) atTop atTop ∧
      Tendsto (fun m : ℕ => J (nn (-(m : ℤ))) - J 0) atTop atBot := by
  have hzero : ∀ x : Vertex, B x x = 0 := fun x => by
    have := hadd x x x
    linarith
  have hnonpos : ∀ i j : ℤ, j ≤ i → B (ℓ i) (ℓ j) ≤ 0 := fun i j hji => by
    have h1 := hnonneg j i hji
    have h2 := hadd (ℓ i) (ℓ j) (ℓ i)
    rw [hzero] at h2
    linarith
  have hbJ : ∀ k : ℤ, B (Wn 0) (Wn (nn k)) = B (ℓ (J 0)) (ℓ (J (nn k))) := fun k => by
    rw [hJ 0, hJ (nn k)]
  refine ⟨?_, ?_⟩
  · have habs := PartE.stepAsym_tendsto_abs_index (ℓ := ℓ) (j := fun m : ℕ => J (nn (m : ℤ))) (J 0)
      (fun m => hJ (nn (m : ℤ)))
      (PartE.stepAsym_norm_tendsto (PartE.stepAsym_abs_tendsto_pos fun m => (hret m).1) hv hp)
    have hgt : ∀ᶠ m : ℕ in atTop, J 0 < J (nn (m : ℤ)) := by
      have h1 := hbp.eventually (lt_mem_nhds hL)
      filter_upwards [h1, eventually_ge_atTop 1] with m h1 hm1
      have hnm : (0 : ℝ) < ((nn (m : ℤ) : ℤ) : ℝ) := by
        have := (hret m).1
        exact_mod_cast (by omega : (0 : ℤ) < nn (m : ℤ))
      by_contra hle
      rw [not_lt] at hle
      have h2 := hnonpos _ _ hle
      rw [← hbJ] at h2
      have h3 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnm.le) h2
      linarith
    exact PartE.stepAsym_tendsto_sub_atTop habs hgt
  · have habs := PartE.stepAsym_tendsto_abs_index (ℓ := ℓ) (j := fun m : ℕ => J (nn (-(m : ℤ)))) (J 0)
      (fun m => hJ (nn (-(m : ℤ))))
      (PartE.stepAsym_norm_tendsto (PartE.stepAsym_abs_tendsto_neg fun m => (hret m).2) hv hm)
    have hlt : ∀ᶠ m : ℕ in atTop, J (nn (-(m : ℤ))) < J 0 := by
      have h1 := hbm.eventually (lt_mem_nhds hL)
      filter_upwards [h1, eventually_ge_atTop 1] with m h1 hm1
      have hnm : ((nn (-(m : ℤ)) : ℤ) : ℝ) < 0 := by
        have := (hret m).2
        exact_mod_cast (by omega : nn (-(m : ℤ)) < 0)
      by_contra hle
      rw [not_lt] at hle
      have h2 := hnonneg _ _ hle
      rw [← hbJ] at h2
      have h3 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hnm.le) h2
      linarith
    exact PartE.stepAsym_tendsto_sub_atBot habs hlt

end MarkedRecordAux

end AhlbergHoffman.A2.PartF
