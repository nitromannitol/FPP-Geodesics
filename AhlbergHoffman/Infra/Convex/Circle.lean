/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The circle of supporting functionals

For a norm `μ` on the plane, the set of supporting functionals is compact (in particular closed)
in `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`, and the gradient-direction map `ρ ↦ ∇ρ / |∇ρ|` is a
homeomorphism from it onto the unit circle. The inverse sends a unit vector `a` to
`⟨a, ·⟩ / h_B(a)`, where `h_B(a)` is the maximum of `⟨a, ·⟩` on the unit ball of `μ`.

## Main statements

* `AhlbergHoffman.Convex.isCompact_setOf_isSupporting`, `isClosed_setOf_isSupporting`.
* `AhlbergHoffman.Convex.supportingHomeomorph` with `supportingHomeomorph_apply`.
-/

public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ σ : ℝ² →L[ℝ] ℝ}

/-- The gradient of a linear functional: `⟪grad ρ, q⟫ = ρ q`. -/
noncomputable def grad (ρ : ℝ² →L[ℝ] ℝ) : ℝ² := (InnerProductSpace.toDual ℝ ℝ²).symm ρ

theorem inner_grad (ρ : ℝ² →L[ℝ] ℝ) (q : ℝ²) : inner ℝ (grad ρ) q = ρ q :=
  InnerProductSpace.toDual_symm_apply

theorem continuous_grad : Continuous grad :=
  (InnerProductSpace.toDual ℝ ℝ²).symm.continuous

theorem grad_ne_zero (hρ : ρ ≠ 0) : grad ρ ≠ 0 := by
  intro h
  apply hρ
  ext q
  rw [← inner_grad, h, inner_zero_left]
  simp

/-- The set of supporting functionals is closed. -/
theorem isClosed_setOf_isSupporting (hμ : ∀ x, μ x = 0 → x = 0) :
    IsClosed {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ} := by
  refine isClosed_of_closure_subset fun ρ hρ ↦ ?_
  obtain ⟨ρs, hρs, hlim⟩ := mem_closure_iff_seq_limit.1 hρ
  have hρs' : ∀ n, IsSupporting μ (ρs n) := hρs
  choose p hp1 hρp hle using hρs'
  have hK : IsCompact {q : ℝ² | μ q = 1} :=
    (isCompact_unitBall hμ).of_isClosed_subset
      (isClosed_eq (continuous_seminorm μ) continuous_const) fun q hq ↦ le_of_eq hq
  obtain ⟨p', hp', ψ, hψ, hconv⟩ := hK.tendsto_subseq (x := p) hp1
  refine ⟨p', hp', ?_, fun q hq ↦ ?_⟩
  · have h := tendsto_apply_apply (hlim.comp hψ.tendsto_atTop) hconv
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun k ↦ (hρp (ψ k)).symm)
  · exact le_of_tendsto' (tendsto_apply_apply hlim tendsto_const_nhds) fun n ↦ hle n q hq

/-- The set of supporting functionals is compact. -/
theorem isCompact_setOf_isSupporting (hμ : ∀ x, μ x = 0 → x = 0) :
    IsCompact {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ} := by
  obtain ⟨C, hC0, hC⟩ := exists_le_mul_norm μ
  refine isCompact_of_isClosed_isBounded (isClosed_setOf_isSupporting hμ) ?_
  refine (isBounded_closedBall (x := (0 : ℝ² →L[ℝ] ℝ)) (r := C)).subset fun ρ hρ ↦ ?_
  rw [mem_closedBall, dist_zero_right]
  exact norm_le_of_le (IsSupporting.le hμ hρ) hC0 hC

/-- The unit normal direction of a functional. -/
noncomputable def normalDir (ρ : ℝ² →L[ℝ] ℝ) : ℝ² := ‖grad ρ‖⁻¹ • grad ρ

theorem norm_normalDir (hρ : ρ ≠ 0) : ‖normalDir ρ‖ = 1 := by
  have h := norm_pos_iff.2 (grad_ne_zero hρ)
  rw [normalDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

/-- Two supporting functionals with the same normal direction are equal. -/
theorem eq_of_normalDir_eq (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    (h : normalDir ρ = normalDir σ) : ρ = σ := by
  have hgρ := norm_pos_iff.2 (grad_ne_zero hρ.ne_zero)
  have hgσ := norm_pos_iff.2 (grad_ne_zero hσ.ne_zero)
  set t := ‖grad σ‖ / ‖grad ρ‖ with ht
  have htpos : 0 < t := div_pos hgσ hgρ
  have hg : grad σ = t • grad ρ := by
    have h' := congrArg (fun v ↦ ‖grad σ‖ • v) h
    simp only [normalDir, smul_smul] at h'
    rw [mul_inv_cancel₀ hgσ.ne', one_smul] at h'
    rw [← h', ht, div_eq_mul_inv]
  have hq : ∀ q, σ q = t * ρ q := fun q ↦ by
    rw [← inner_grad, ← inner_grad, hg, real_inner_smul_left]
  obtain ⟨p, hp1, hρp, hρle⟩ := hρ
  obtain ⟨p', hp'1, hσp', hσle⟩ := hσ
  have h1 : t ≤ 1 := by
    have := hσle p hp1.le
    rwa [hq, hρp, mul_one] at this
  have h2 : 1 ≤ t := by
    have := hρle p' hp'1.le
    rw [hq, mul_comm] at hσp'
    have hρp' : ρ p' = t⁻¹ := by
      field_simp
      linarith
    rw [hρp'] at this
    rwa [inv_le_one₀ htpos] at this
  have ht1 : t = 1 := le_antisymm h1 h2
  ext q
  rw [hq, ht1, one_mul]

/-- Every unit vector is the normal direction of a supporting functional. -/
theorem exists_isSupporting_normalDir (hμ : ∀ x, μ x = 0 → x = 0) {a : ℝ²} (ha : ‖a‖ = 1) :
    ∃ ρ, IsSupporting μ ρ ∧ normalDir ρ = a := by
  have hK := isCompact_unitBall hμ
  have hne : ({q : ℝ² | μ q ≤ 1}).Nonempty := ⟨0, by simp⟩
  obtain ⟨p, hpB, hmax⟩ := hK.exists_isMaxOn hne (innerSL ℝ a).continuous.continuousOn
  have hpB' : μ p ≤ 1 := hpB
  have hmax' : ∀ q, μ q ≤ 1 → inner ℝ a q ≤ inner ℝ a p := fun q hq ↦ by
    have := hmax (show q ∈ {q : ℝ² | μ q ≤ 1} from hq)
    simpa [innerSL_apply_apply] using this
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hμa := pos_of_ne_zero hμ ha0
  have hhpos : 0 < inner ℝ a p := by
    have hq : μ ((μ a)⁻¹ • a) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμa, inv_mul_cancel₀ hμa.ne']
    have := hmax' _ hq
    rw [inner_smul_right, real_inner_self_eq_norm_sq, ha] at this
    have h' : 0 < (μ a)⁻¹ * 1 ^ 2 := by positivity
    linarith
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hhpos
  have hμp := pos_of_ne_zero hμ hp0
  have hp1 : μ p = 1 := by
    refine le_antisymm hpB' ?_
    have hq : μ ((μ p)⁻¹ • p) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμp, inv_mul_cancel₀ hμp.ne']
    have := hmax' _ hq
    rw [inner_smul_right] at this
    by_contra hlt
    push Not at hlt
    have h2 : inner ℝ a p < (μ p)⁻¹ * inner ℝ a p := by
      rw [lt_inv_mul_iff₀ hμp]
      nlinarith
    linarith
  set h := inner ℝ a p with hh
  refine ⟨h⁻¹ • innerSL ℝ a, ⟨p, hp1, ?_, fun q hq ↦ ?_⟩, ?_⟩
  · simp [innerSL_apply_apply, ← hh, inv_mul_cancel₀ hhpos.ne']
  · have := hmax' q hq
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hhpos, mul_one]
    exact this
  · have hg : grad (h⁻¹ • innerSL ℝ a) = h⁻¹ • a := by
      refine ext_inner_right ℝ fun q ↦ ?_
      rw [inner_grad, real_inner_smul_left]
      simp [innerSL_apply_apply]
    rw [normalDir, hg, norm_smul, ha, mul_one, norm_inv, Real.norm_of_nonneg hhpos.le, smul_smul,
      inv_inv, mul_inv_cancel₀ hhpos.ne', one_smul]

/-- **The circle of supporting functionals.** The gradient-direction map is a homeomorphism from
the set of supporting functionals onto the unit circle. -/
noncomputable def supportingHomeomorph (hμ : ∀ x, μ x = 0 → x = 0) :
    {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ} ≃ₜ sphere (0 : ℝ²) 1 :=
  have : CompactSpace {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ} :=
    isCompact_iff_compactSpace.1 (isCompact_setOf_isSupporting hμ)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun ρ ↦ ⟨normalDir ρ.1, by simpa using norm_normalDir (IsSupporting.ne_zero ρ.2)⟩)
      ⟨fun ρ σ h ↦ Subtype.ext (eq_of_normalDir_eq ρ.2 σ.2 (congrArg Subtype.val h)),
        fun a ↦ by
          obtain ⟨ρ, hρ, hρa⟩ := exists_isSupporting_normalDir hμ (a := a.1) (by simp)
          exact ⟨⟨ρ, hρ⟩, Subtype.ext hρa⟩⟩)
    (by
      refine Continuous.subtype_mk ?_ _
      show Continuous fun ρ : {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ} ↦ ‖grad ρ.1‖⁻¹ • grad ρ.1
      have hinv : Continuous fun ρ : {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ} ↦ ‖grad ρ.1‖⁻¹ :=
        (continuous_norm.comp (continuous_grad.comp continuous_subtype_val)).inv₀
          fun ρ ↦ norm_ne_zero_iff.2 (grad_ne_zero (IsSupporting.ne_zero ρ.2))
      exact hinv.smul (continuous_grad.comp continuous_subtype_val))

theorem supportingHomeomorph_apply (hμ : ∀ x, μ x = 0 → x = 0)
    (ρ : {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ}) :
    (supportingHomeomorph hμ ρ : ℝ²) = ‖grad ρ.1‖⁻¹ • grad ρ.1 := by
  rfl

end AhlbergHoffman.Convex
