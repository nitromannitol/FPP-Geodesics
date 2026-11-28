/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Statements.Plane
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
# Analytic helpers for `tendsto_excess_atTop_of_transverse`

Plane-level facts used in the transverse-escape argument (Part IV, Section 6):

* `transverseEscape_exists_sign_subseq`: an infinite set of integers contains a sequence `ε φ(n)` with
  `ε = ±1` and `φ` strictly increasing;
* `transverseEscape_tendsto_unit`: along `a + m_n t` with `m_n → ∞` the norm diverges and the unit vector
  tends to `t / ‖t‖`;
* `transverseEscape_isLittleO_seq`: the normalised-error form of a cofinite limit, restricted to an escaping
  sequence of lattice points, is a little-o statement;
* `transverseEscape_core_analytic`: if the passage time to a root `W` is both `μ(Y - W) + o(|Y - W|)` and
  `C - ρ(Y) + o(|Y|)` along an escaping sequence with unit direction `h`, then `μ h + ρ h = 0`.
-/

public section

open Filter Set Topology Asymptotics

namespace AhlbergHoffman.A2.EndBoundary

/-- An infinite set of integers contains a sequence `ε φ(n)` with `ε = ±1` and `φ` strictly increasing. -/
theorem transverseEscape_exists_sign_subseq {P : ℤ → Prop} (h : ∃ᶠ i in cofinite, P i) :
    ∃ (ε : ℤ) (φ : ℕ → ℕ), (ε = 1 ∨ ε = -1) ∧ StrictMono φ ∧ ∀ n : ℕ, P (ε * (φ n : ℤ)) := by
  have hor : (∃ᶠ m : ℕ in atTop, P (m : ℤ)) ∨ (∃ᶠ m : ℕ in atTop, P (-(m : ℤ))) := by
    by_contra hcon
    rw [not_or, Filter.not_frequently, Filter.not_frequently] at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and h2)
    refine (Filter.frequently_cofinite_iff_infinite.1 h) ?_
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun i hi => ?_
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · by_cases hn : N ≤ n
      · exact absurd hi (hN n hn).1
      · rw [Set.mem_Icc]
        omega
    · by_cases hn : N ≤ n
      · exact absurd hi (hN n hn).2
      · rw [Set.mem_Icc]
        omega
  rcases hor with h1 | h2
  · obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop h1
    exact ⟨1, φ, Or.inl rfl, hφ, fun n => by simpa using hP n⟩
  · obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop h2
    exact ⟨-1, φ, Or.inr rfl, hφ, fun n => by simpa using hP n⟩

/-- Normalisation by a positive scalar does not change the unit vector. -/
theorem transverseEscape_unit_smul (c : ℝ) (x : Plane) (hc : 0 < c) :
    ‖c • x‖⁻¹ • c • x = ‖x‖⁻¹ • x := by
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.1 hx
    simp [hx0]
  · rw [norm_smul_of_nonneg hc.le, smul_smul]
    congr 1
    field_simp

/-- Along `a + m_n t` with `m_n → ∞` and `t ≠ 0` the norm diverges and the unit vector tends to
`t / ‖t‖`. -/
theorem transverseEscape_tendsto_unit (a t : Plane) (ht : t ≠ 0) (m : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => ‖a + m n • t‖) atTop atTop ∧
      Tendsto (fun n => ‖a + m n • t‖⁻¹ • (a + m n • t)) atTop (𝓝 (‖t‖⁻¹ • t)) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have h1 : Tendsto (fun n => m n * ‖t‖ - ‖a‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hm.atTop_mul_const htn)
  refine ⟨tendsto_atTop_mono (fun n => ?_) h1, ?_⟩
  · have h2 : ‖m n • t‖ ≤ ‖a + m n • t‖ + ‖a‖ := by
      simpa using norm_sub_le (a + m n • t) a
    rw [norm_smul, Real.norm_eq_abs] at h2
    nlinarith [le_abs_self (m n), mul_le_mul_of_nonneg_right (le_abs_self (m n)) htn.le]
  · have hv : Tendsto (fun n => (m n)⁻¹ • a + t) atTop (𝓝 t) := by
      have := ((tendsto_inv_atTop_zero.comp hm).smul_const a).add_const t
      simpa using this
    have hlim := (hv.norm.inv₀ (norm_ne_zero_iff.2 ht)).smul hv
    refine hlim.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hsplit : a + m n • t = m n • ((m n)⁻¹ • a + t) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [hsplit, transverseEscape_unit_smul _ _ hn]

/-- The normalised-error form of a cofinite limit, restricted to an escaping sequence of lattice
points, is a little-o statement. -/
theorem transverseEscape_isLittleO_seq {F : ℤ × ℤ → ℝ}
    (hF : Tendsto (fun z : ℤ × ℤ => |F z| / ‖toPlane z‖) cofinite (𝓝 0))
    {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite) :
    (fun n => F (z n)) =o[atTop] (fun n => ‖toPlane (z n)‖) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := (hF.comp hz).eventually (gt_mem_nhds hc)
  have h2 : ∀ᶠ n in atTop, z n ≠ 0 := hz.eventually (Filter.eventually_cofinite_ne 0)
  filter_upwards [h1, h2] with n h1 h2
  have hpos : 0 < ‖toPlane (z n)‖ := norm_pos_iff.2 (AhlbergHoffman.Shape.toPlane_ne_zero h2)
  simp only [Function.comp] at h1
  rw [div_lt_iff₀ hpos] at h1
  simpa [Real.norm_eq_abs] using h1.le

/-- If the passage time to the root `W` is `μ(Y - W) + o(|Y - W|)` and `C - ρ(Y) + o(|Y|)` along a sequence
`Y` escaping to infinity with unit direction `h` from `W`, then `μ h + ρ h = 0`. -/
theorem transverseEscape_core_analytic (μ : Seminorm ℝ Plane) (hμ : Continuous μ)
    (ρ : Plane →L[ℝ] ℝ) (Y : ℕ → Plane) (W : Plane) (T : ℕ → ℝ) (C : ℝ)
    (hY : Tendsto (fun n => ‖Y n - W‖) atTop atTop) (h : Plane)
    (hdir : Tendsto (fun n => ‖Y n - W‖⁻¹ • (Y n - W)) atTop (𝓝 h))
    (h1 : (fun n => T n - μ (Y n - W)) =o[atTop] (fun n => ‖Y n - W‖))
    (h2 : (fun n => T n - (C - ρ (Y n))) =o[atTop] (fun n => ‖Y n‖)) :
    μ h + ρ h = 0 := by
  have hO : (fun n => ‖Y n‖) =O[atTop] (fun n => ‖Y n - W‖) := by
    refine Asymptotics.IsBigO.of_bound (1 + ‖W‖) ?_
    filter_upwards [hY.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    have h3 : ‖Y n‖ ≤ ‖Y n - W‖ + ‖W‖ := by
      simpa using norm_add_le (Y n - W) W
    nlinarith [norm_nonneg W]
  have h2' := h2.trans_isBigO hO
  have hc : (fun _ : ℕ => C - ρ W) =o[atTop] (fun n => ‖Y n - W‖) := by
    rw [Asymptotics.isLittleO_const_left]
    right
    simpa [Function.comp_def] using hY
  have hsum : (fun n => μ (Y n - W) + ρ (Y n - W)) =o[atTop] (fun n => ‖Y n - W‖) := by
    refine ((h2'.sub h1).add hc).congr_left fun n => ?_
    simp only [map_sub]
    ring
  have hdiv := hsum.tendsto_div_nhds_zero
  have hlim : Tendsto (fun n => μ (‖Y n - W‖⁻¹ • (Y n - W)) + ρ (‖Y n - W‖⁻¹ • (Y n - W)))
      atTop (𝓝 (μ h + ρ h)) :=
    ((hμ.tendsto h).comp hdir).add ((ρ.continuous.tendsto h).comp hdir)
  have heq : (fun n => μ (‖Y n - W‖⁻¹ • (Y n - W)) + ρ (‖Y n - W‖⁻¹ • (Y n - W))) =
      fun n => (μ (Y n - W) + ρ (Y n - W)) / ‖Y n - W‖ := by
    funext n
    rw [map_smul_eq_mul, map_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      smul_eq_mul]
    ring
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim hdiv

end AhlbergHoffman.A2.EndBoundary
