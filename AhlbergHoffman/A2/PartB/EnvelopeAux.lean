/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir

/-!
# Analytic consequence of a raywise upper envelope.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB

theorem dir_mem_contact_of_normalized_upper
    (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ) (x : ℤ × ℤ) (ω : Config)
    {g : ℕ → ℤ × ℤ}
    (hshape : Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hesc : Tendsto g atTop cofinite)
    (hsa : IsSupporting μ a) (hsb : IsSupporting μ b)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (passageTime ω x (g k) : ℝ) / ‖toPlane (g k - x)‖ ≤
        max (a (unitDir (g k - x))) (b (unitDir (g k - x))) + ε) :
    dir g ⊆ contactArc μ a ∪ contactArc μ b := by
  intro u hu
  have hleA : a u ≤ μ.1 u := Convex.IsSupporting.le μ.2 hsa u
  have hleB : b u ≤ μ.1 u := Convex.IsSupporting.le μ.2 hsb u
  obtain ⟨ψ, hψmono, hψu⟩ := hu.2.tendsto_subseq
  have hψtop : Tendsto ψ atTop atTop := hψmono.tendsto_atTop
  have hzesc : Tendsto (fun k => g (ψ k)) atTop cofinite := hesc.comp hψtop
  have hrG : Tendsto (fun k => ‖toPlane (g (ψ k))‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hzesc
  have hrGpos : ∀ᶠ k : ℕ in atTop, 0 < ‖toPlane (g (ψ k))‖ :=
    hrG.eventually (eventually_gt_atTop 0)
  have hsubesc : Tendsto (fun k => g (ψ k) - x) atTop cofinite := by
    have hinj : Function.Injective (fun z : ℤ × ℤ => z - x) := by
      intro z w h
      have h' := congrArg (fun q : ℤ × ℤ => q + x) h
      simpa using h'
    exact hinj.tendsto_cofinite.comp hzesc
  have hr : Tendsto (fun k => ‖toPlane (g (ψ k) - x)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hsubesc
  have hrpos : ∀ᶠ k : ℕ in atTop, 0 < ‖toPlane (g (ψ k) - x)‖ :=
    hr.eventually (eventually_gt_atTop 0)
  have hshape' := hshape.comp hsubesc
  have hdir : Tendsto (fun k => unitDir (g (ψ k))) atTop (𝓝 u) := hψu
  have hinvG : Tendsto (fun k => (‖toPlane (g (ψ k))‖)⁻¹) atTop (𝓝 0) :=
    hrG.inv_tendsto_atTop
  have hunitDist : Tendsto (fun k =>
      ‖unitDir (g (ψ k) - x) - unitDir (g (ψ k))‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k => 2 * ‖toPlane x‖ * (‖toPlane (g (ψ k))‖)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hinvG :
        Tendsto (fun k => (2 * ‖toPlane x‖) * (‖toPlane (g (ψ k))‖)⁻¹)
          atTop (𝓝 ((2 * ‖toPlane x‖) * 0)))
    have hle : ∀ᶠ k : ℕ in atTop,
        ‖unitDir (g (ψ k) - x) - unitDir (g (ψ k))‖ ≤
          2 * ‖toPlane x‖ * (‖toPlane (g (ψ k))‖)⁻¹ := by
      filter_upwards [hrGpos] with k hk
      have hest := R418.Trap.norm_unitDir_sub_le
        (a := toPlane (g (ψ k) - x)) (b := toPlane (g (ψ k))) (norm_pos_iff.1 hk)
      simpa [unitDir, R418.toPlane_sub, norm_neg, div_eq_mul_inv, mul_assoc] using hest
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hle hbound
  have hdirShift : Tendsto (fun k => unitDir (g (ψ k) - x)) atTop (𝓝 u) := by
    have hsub : Tendsto (fun k =>
        unitDir (g (ψ k) - x) - unitDir (g (ψ k))) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero).2 hunitDist
    simpa using hsub.add hdir
  have hmuDir : Tendsto (fun k => μ.1 (unitDir (g (ψ k) - x))) atTop (𝓝 (μ.1 u)) :=
    (Convex.continuous_seminorm μ.1).tendsto u |>.comp hdirShift
  let Tn : ℕ → ℝ := fun k =>
    (passageTime ω x (g (ψ k)) : ℝ) / ‖toPlane (g (ψ k) - x)‖
  let En : ℕ → ℝ := fun k =>
    ((passageTime ω x (x + (g (ψ k) - x)) : ℝ) - μ.1 (toPlane (g (ψ k) - x))) /
      ‖toPlane (g (ψ k) - x)‖
  have hErr : Tendsto En atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero En).2
    have hAbs : Tendsto (fun k =>
        |(passageTime ω x (x + (g (ψ k) - x)) : ℝ) -
          μ.1 (toPlane (g (ψ k) - x))| / ‖toPlane (g (ψ k) - x)‖) atTop (𝓝 0) := hshape'
    have hEq : (fun k => |En k|) =ᶠ[atTop] fun k =>
        |(passageTime ω x (x + (g (ψ k) - x)) : ℝ) -
          μ.1 (toPlane (g (ψ k) - x))| / ‖toPlane (g (ψ k) - x)‖ := by
      filter_upwards [hrpos] with k hk
      simp [En, abs_div, abs_of_pos hk]
    exact hAbs.congr' hEq.symm
  have hTidentity : Tn =ᶠ[atTop] fun k => En k + μ.1 (unitDir (g (ψ k) - x)) := by
    filter_upwards [hrpos] with k hk
    have hnorm : ‖toPlane (g (ψ k) - x)‖ ≠ 0 := ne_of_gt hk
    simp only [Tn, En, unitDir, div_eq_mul_inv]
    have hz : x + (g (ψ k) - x) = g (ψ k) := by simp
    rw [hz]
    rw [map_smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hk.le)]
    field_simp
    ring
  have hT : Tendsto Tn atTop (𝓝 (μ.1 u)) := by
    simpa using (hErr.add hmuDir).congr' hTidentity.symm
  let An : ℕ → ℝ := fun k => a (unitDir (g (ψ k) - x))
  let Bn : ℕ → ℝ := fun k => b (unitDir (g (ψ k) - x))
  have hA : Tendsto An atTop (𝓝 (a u)) := a.continuous.continuousAt.tendsto.comp hdirShift
  have hB : Tendsto Bn atTop (𝓝 (b u)) := b.continuous.continuousAt.tendsto.comp hdirShift
  have hmax : Tendsto (fun k => max (An k) (Bn k)) atTop
      (𝓝 (max (a u) (b u))) := hA.max hB
  have hμmax : μ.1 u ≤ max (a u) (b u) := by
    by_contra hnot
    have hgap : 0 < μ.1 u - max (a u) (b u) := sub_pos.mpr (lt_of_not_ge hnot)
    let δ := (μ.1 u - max (a u) (b u)) / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hup : ∀ᶠ k : ℕ in atTop, Tn k ≤ max (An k) (Bn k) + δ := by
      filter_upwards [hψtop.eventually (hupper δ hδ)] with k hk
      simpa [Tn, An, Bn] using hk
    have hlim : Tendsto (fun k => max (An k) (Bn k) + δ) atTop
        (𝓝 (max (a u) (b u) + δ)) := by
      simpa using hmax.add (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ))
    have hineq := le_of_tendsto_of_tendsto hT hlim hup
    dsimp [δ] at hineq
    linarith
  have heq : μ.1 u = max (a u) (b u) := le_antisymm hμmax (max_le hleA hleB)
  rcases le_total (a u) (b u) with hab | hba
  · have hcontact : μ.1 u = b u := by simpa [max_eq_right hab] using heq
    exact Or.inr ⟨hu.1, hcontact⟩
  · have hcontact : μ.1 u = a u := by simpa [max_eq_left hba] using heq
    exact Or.inl ⟨hu.1, hcontact⟩

end AhlbergHoffman.A2.PartB
