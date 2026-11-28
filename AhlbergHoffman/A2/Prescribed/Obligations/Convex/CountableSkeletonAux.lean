/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.PartA.GapCornerAux

/-!
# Helpers for the countable skeleton of `E_*`

* a supporting segment `I_p` has finitely many extreme points (at most two, by collinearity in the
  coordinate `gapLam p`);
* every corner `p` of the unit sphere is of the form `u / μ(u)` for a corner direction `u`.
-/

public section

open Set

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.PartA

/-- Three extreme points of `I_p` cannot be ordered strictly by the coordinate `gapLam p`. -/
theorem skeletonAux_no_middle (μ : PlaneNorm) {p : Plane} (hp : μ.1 p = 1)
    {x y z : Plane →L[ℝ] ℝ} (hx : x ∈ (supportSet μ p).extremePoints ℝ)
    (hy : y ∈ (supportSet μ p).extremePoints ℝ) (hz : z ∈ (supportSet μ p).extremePoints ℝ)
    (hxy : gapLam p x < gapLam p y) (hyz : gapLam p y < gapLam p z) : False := by
  obtain ⟨hyS, hext⟩ := mem_extremePoints.mp hy
  have hxS := hx.1
  have hzS := hz.1
  have hd : 0 < gapLam p z - gapLam p x := by linarith
  set α : ℝ := (gapLam p z - gapLam p y) / (gapLam p z - gapLam p x) with hα
  set β : ℝ := (gapLam p y - gapLam p x) / (gapLam p z - gapLam p x) with hβ
  have hα0 : 0 < α := div_pos (by linarith) hd
  have hβ0 : 0 < β := div_pos (by linarith) hd
  have hαβ : α + β = 1 := by
    rw [hα, hβ, ← add_div, div_eq_one_iff_eq hd.ne']
    ring
  have hwp : (α • x + β • z) p = 1 := by
    simp [hxS.2, hzS.2, hαβ]
  have hlam : gapLam p (α • x + β • z) = gapLam p y := by
    rw [gapLam_add_smul, hα, hβ]
    field_simp
    ring
  have hw : α • x + β • z = y := eq_of_gapLam_eq hp hwp hyS.2 hlam
  obtain ⟨h1, -⟩ := hext x hxS z hzS ⟨α, β, hα0, hβ0, hαβ, hw⟩
  rw [h1] at hxy
  exact lt_irrefl _ hxy

/-- The extreme points of a supporting segment `I_p` form a finite set. -/
theorem skeletonAux_finite_extremePoints_supportSet (μ : PlaneNorm) {p : Plane}
    (hp : μ.1 p = 1) : ((supportSet μ p).extremePoints ℝ).Finite := by
  set E := (supportSet μ p).extremePoints ℝ with hE
  have hinj : ∀ {a b : Plane →L[ℝ] ℝ}, a ∈ E → b ∈ E → gapLam p a = gapLam p b → a = b :=
    fun ha hb h => eq_of_gapLam_eq hp ha.1.2 hb.1.2 h
  by_cases hne : E.Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases hsub : E ⊆ {a}
    · exact (Set.finite_singleton a).subset hsub
    · obtain ⟨b, hb, hba⟩ := Set.not_subset.mp hsub
      have hba' : b ≠ a := hba
      refine (Set.toFinite {a, b}).subset fun c hc => ?_
      by_contra hcab
      have hca : c ≠ a := fun h => hcab (Or.inl h)
      have hcb : c ≠ b := fun h => hcab (Or.inr h)
      have hga : gapLam p a ≠ gapLam p b := fun h => hba' (hinj hb ha h.symm)
      have hgc : gapLam p c ≠ gapLam p a := fun h => hca (hinj hc ha h)
      have hgd : gapLam p c ≠ gapLam p b := fun h => hcb (hinj hc hb h)
      rcases lt_or_gt_of_ne hga with h1 | h1 <;> rcases lt_or_gt_of_ne hgc with h2 | h2 <;>
        rcases lt_or_gt_of_ne hgd with h3 | h3
      all_goals first
        | exact skeletonAux_no_middle μ hp ha hb hc h1 h3
        | exact skeletonAux_no_middle μ hp hb ha hc (by linarith) h2
        | exact skeletonAux_no_middle μ hp ha hc hb h2 h3
        | exact skeletonAux_no_middle μ hp hc ha hb h2 h1
        | exact skeletonAux_no_middle μ hp hb hc ha h3 h2
        | exact skeletonAux_no_middle μ hp hc hb ha h3 (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- A corner `p` of the unit sphere equals `u / μ(u)` for a corner direction `u`. -/
theorem skeletonAux_exists_isCornerDirection (μ : PlaneNorm) {p : Plane} (hp : IsCorner μ p) :
    ∃ u : Plane, IsCornerDirection μ u ∧ (μ.1 u)⁻¹ • u = p := by
  have hp1 : μ.1 p = 1 := hp.1
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hmu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
    rw [map_smul_eq_mul, hp1, mul_one, norm_inv, norm_norm]
  have hback : (μ.1 (‖p‖⁻¹ • p))⁻¹ • (‖p‖⁻¹ • p) = p := by
    rw [hmu, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  refine ⟨‖p‖⁻¹ • p, ⟨?_, ?_⟩, hback⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [hback]
    exact hp

end AhlbergHoffman.A2.Prescribed
