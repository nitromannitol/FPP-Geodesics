/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.ToPlane

/-!
# Positivity of the Busemann function on a translated cone: helpers

Three ingredients of `busemann_pos_of_mem_translatedCone`: additivity of the Busemann limit in the
base point (`busemannPos_eq_sub`), a uniform lower bound `m ‖x‖ ≤ ρ x` of a form on a closed cone on
which it is positive (`busemannPos_exists_mul_le`), and the lower bound for `B 0 y` coming from the
linear asymptote (`busemannPos_exists_norm_bound`).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- Additivity of Busemann limits in the base point: `B(w, z) = B(0, z) - B(0, w)`. -/
theorem busemannPos_eq_sub {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (w z : ℤ × ℤ) : B w z = B 0 z - B 0 w := by
  have h1 := (hB 0 z).sub (hB 0 w)
  refine tendsto_nhds_unique (hB w z) (h1.congr fun k => ?_)
  ring

/-- A linear form positive on a closed cone away from `0` dominates a positive multiple of the norm
on the cone. -/
theorem busemannPos_exists_mul_le (C : Set Plane) (hCc : IsClosed C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (ρ : Plane →L[ℝ] ℝ)
    (hρ : ∀ x ∈ C, x ≠ 0 → 0 < ρ x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ C, m * ‖x‖ ≤ ρ x := by
  have hmem : ∀ x ∈ C, x ≠ 0 → ‖x‖⁻¹ • x ∈ C ∩ Metric.sphere (0 : Plane) 1 := by
    intro x hx hx0
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine ⟨hCk x hx _ (inv_nonneg.2 hn.le), ?_⟩
    simp [norm_smul, hn.ne']
  by_cases hne : (C ∩ Metric.sphere (0 : Plane) 1).Nonempty
  · have hcomp : IsCompact (C ∩ Metric.sphere (0 : Plane) 1) :=
      (isCompact_sphere (0 : Plane) 1).inter_left hCc
    obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn hne ρ.continuous.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      have := hu.2
      simp [h] at this
    refine ⟨ρ u, hρ u hu.1 hu0, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have h1 : ρ u ≤ ρ (‖x‖⁻¹ • x) := isMinOn_iff.1 hmin _ (hmem x hx hx0)
      have h2 : ρ x = ‖x‖ * ρ (‖x‖⁻¹ • x) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      rw [h2]
      nlinarith
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact absurd (hmem x hx hx0) (fun h => hne ⟨_, h⟩)

/-- The asymptote `|B 0 y - ρ y| / ‖y‖ → 0` gives, for every `ε > 0`, a lower bound
`B 0 y > ρ y - ε ‖y‖` for all sufficiently remote lattice points `y`. -/
theorem busemannPos_exists_norm_bound {B : ℤ × ℤ → ℤ × ℤ → ℝ} {ρ : Plane →L[ℝ] ℝ}
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ y : ℤ × ℤ, R ≤ ‖toPlane y‖ →
      ρ (toPlane y) - ε * ‖toPlane y‖ < B 0 y := by
  have hev : ∀ᶠ y in cofinite, |B 0 y - ρ (toPlane y)| / ‖toPlane y‖ < ε :=
    hlin.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_cofinite] at hev
  obtain ⟨M, hM⟩ := (hev.image (fun y : ℤ × ℤ => ‖toPlane y‖)).bddAbove
  refine ⟨max 1 (M + 1), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ ‖toPlane y‖ := (le_max_left _ _).trans hy
  have hyM : M < ‖toPlane y‖ := lt_of_lt_of_le (lt_add_one M) ((le_max_right _ _).trans hy)
  have hnot : ¬ ¬ (|B 0 y - ρ (toPlane y)| / ‖toPlane y‖ < ε) := fun h =>
    absurd (hM (Set.mem_image_of_mem _ h)) (not_le.2 hyM)
  have hlt := not_not.1 hnot
  rw [div_lt_iff₀ (lt_of_lt_of_le one_pos hy1)] at hlt
  have := (abs_lt.1 hlt).1
  linarith

end AhlbergHoffman.A2.Faces
