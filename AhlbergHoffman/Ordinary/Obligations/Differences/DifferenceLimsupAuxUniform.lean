/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Sequences
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceLimsupAuxBounded
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceLimsupAuxFar

/-!
# The upper error: uniform form and case exhaustion

Auxiliary lemma for the upper error (Part I, Section 7): for every `ε > 0` there is `B` with
`T(0, z) - T(b, z) - μ(z) + μ(z - b) ≤ ε |b|` for all `z` and all `b` with `|b| ≥ B`. A violating family is a
sequence `(b n, z n)` with `|b n| → ∞`; the bounded-ratio case is excluded for every bound `C` on `|z n| / |b n|`, and
a subsequence with convergent directions (compactness of the circle) falls under the far-terminal case.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.DifferenceLimsupAux

/-- The normalized point `x̂ = x / |x|` of a lattice point has norm at most `1`. -/
theorem norm_unitDir_le_one (x : ℤ × ℤ) : ‖unitDir x‖ ≤ 1 := by
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm]
  by_cases h : ‖toPlane x‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- The normalized point `x̂` of a lattice point `x` with `x ≠ 0` has norm `1`. -/
theorem norm_unitDir_eq_one {x : ℤ × ℤ} (h : ‖toPlane x‖ ≠ 0) : ‖unitDir x‖ = 1 := by
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- **The upper error, uniform form.** If the shape estimate and the first secant bound hold at `ω` and `μ` is
differentiable away from `0`, then for every `ε > 0` there is `B` such that the upper error is at most `ε |b|` for
all `z` and all `b` with `|b| ≥ B`. -/
theorem exists_forall_upperErr_le (μ : PlaneNorm)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x) (ω : Config)
    (hshape : ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℤ × ℤ,
      |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * (‖toPlane x‖ + ‖toPlane y‖) + K)
    (hsec : ∀ u : Plane, ‖u‖ = 1 → ∀ R : ℕ → ℕ, Tendsto R atTop atTop → ∀ (y z : ℕ → ℤ × ℤ) (v : Plane),
      Tendsto (fun n => (R n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 v) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop → Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (passageTime ω 0 (z n) : ℝ) - passageTime ω (y n) (z n) ≤ (fderiv ℝ (⇑μ.1) u v + ε) * R n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ b z : ℤ × ℤ, B ≤ ‖toPlane b‖ → upperErr μ ω b z ≤ ε * ‖toPlane b‖ := by
  by_contra hcon
  push Not at hcon
  choose b z hbB hbz using fun n : ℕ => hcon ((n : ℝ) + 1)
  have hb : Tendsto (fun n => ‖toPlane (b n)‖) atTop atTop :=
    tendsto_atTop_mono hbB (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  -- the terminals are far: `|z n| / |b n| → ∞`
  have hz : ∀ C : ℝ, ∀ᶠ n in atTop, C * ‖toPlane (b n)‖ ≤ ‖toPlane (z n)‖ := by
    intro C
    rcases le_or_gt C 0 with hC | hC
    · exact Eventually.of_forall fun n => (mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg _)).trans
        (norm_nonneg _)
    · obtain ⟨B, hB⟩ := exists_upperErr_le_of_norm_le μ ω hshape hC.le hε
      filter_upwards [hb.eventually_ge_atTop B] with n hn
      by_contra hlt
      push Not at hlt
      exact absurd (hB (b n) (z n) hn hlt.le) (not_le.2 (hbz n))
  have hzpos : ∀ᶠ n in atTop, ‖toPlane (z n)‖ ≠ 0 := by
    filter_upwards [hz 1, hb.eventually_ge_atTop 1] with n h1 h2
    linarith
  -- compactness of the circle: a subsequence with convergent directions
  have hmem : ∃ᶠ n in atTop, (unitDir (z n), unitDir (b n)) ∈
      Metric.sphere (0 : Plane) 1 ×ˢ Metric.sphere (0 : Plane) 1 := by
    refine (hzpos.and (hb.eventually_ge_atTop 1)).frequently.mono fun n hn => ?_
    simp only [mem_prod, mem_sphere_iff_norm, sub_zero]
    exact ⟨norm_unitDir_eq_one hn.1, norm_unitDir_eq_one (by linarith [hn.2])⟩
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : Plane) 1).prod (isCompact_sphere (0 : Plane) 1)).tendsto_subseq' hmem
  rw [mem_sphere_iff_norm, sub_zero] at hu
  have hzu : Tendsto (fun n => unitDir (z (φ n))) atTop (𝓝 u) := ((continuous_fst.tendsto (u, v)).comp hlim)
  have hbv : Tendsto (fun n => unitDir (b (φ n))) atTop (𝓝 v) := ((continuous_snd.tendsto (u, v)).comp hlim)
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hfar := eventually_upperErr_le_of_far μ hd ω hsec (fun n => b (φ n)) (fun n => z (φ n)) u v hu
    (hb.comp hφt) (fun C => hφt.eventually (hz C)) hzu hbv hε
  obtain ⟨n, hn⟩ := hfar.exists
  exact absurd hn (not_le.2 (hbz (φ n)))

end AhlbergHoffman.Ordinary.DifferenceLimsupAux
