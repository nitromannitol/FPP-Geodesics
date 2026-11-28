/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Smooth
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.RayMemPrefixLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.NoBigeodesicArm
public import AhlbergHoffman.A2.Prescribed.Main.Directions
public import AhlbergHoffman.A2.Core.Metric

/-!
# Proof of `AhlbergHoffman.A2.fixed_direction_coalescence`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/FixedDirection.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 1.3** (AH Theorem 2.2 under A2). Under A2, let `u` be a unit
vector such that `u/μ(u)` has a unique supporting functional `r_u`. Then `r_u ∈ D`; for the
canonical family `G_{r_u}`, almost surely every ray accumulating at `u` coalesces with it; and
almost surely no two disjoint rays accumulate at `u` and no bigeodesic has an arm accumulating at
`u`. -/
theorem fixed_direction_coalescence (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru}) :
    ru ∈ slopeSet P ∧
      (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G ru →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, u ∈ dir g → Coalesce g (G ω x)) ∧
      ∀ᵐ ω ∂P, (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
        ¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g :=
  by
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  set p : Plane := (μ.1 u)⁻¹ • u with hpdef
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hμu : 0 < μ.1 u := lt_of_le_of_ne (apply_nonneg _ _) (fun h => hu0 (μ.2 u h.symm))
  have hp1 : μ.1 p = 1 := by
    rw [hpdef, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμu),
      inv_mul_cancel₀ hμu.ne']
  have hmem : ru ∈ {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r p = 1} := by
    rw [hru]
    exact rfl
  have htan : IsTangent μ ru := by
    obtain ⟨⟨q, -, -, hbd⟩, hrup⟩ := hmem
    refine ⟨p, hp1, hrup, hbd, fun σ ⟨hσp, hσ⟩ => ?_⟩
    have : σ ∈ {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r p = 1} := ⟨⟨p, hp1, hσp, hσ⟩, hσp⟩
    rw [hru] at this
    exact this
  have hruE : ru ∈ extremeSlopes μ := Prescribed.mem_extremeSlopes_of_isTangent μ ru htan
  have hsmooth : ∀ v ∈ ({u} : Set Plane), IsSmoothDirection μ v ∧
      supportSet μ ((μ.1 v)⁻¹ • v) = {ru} := by
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨⟨hu, hp1, ru, hru⟩, hru⟩
  obtain ⟨G', hG', hev⟩ := Prescribed.exclusion_smooth P hP μ hμ {u} isCompact_singleton
    (Set.singleton_nonempty u) ru hsmooth
  -- on a common full event, every ray with direction `u` is the ray of `G'`
  have hcore : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ (∀ x, prefixLimitSet ω x {u} = {G' ω x}) ∧
      (∀ y, (ancestors (G' ω) y).Finite) ∧ (∀ x, G' ω x ∈ rays ω x) ∧
      ∀ x y, Coalesce (G' ω x) (G' ω y) := by
    filter_upwards [ae_isMetricConfig P hP, hev, hG'.1.2.1, hG'.1.2.2.2] with ω h1 h2 h3 h4
    exact ⟨h1, h2.1, h2.2, h3, h4⟩
  have heq : ∀ ω, IsMetricConfig ω → (∀ x, prefixLimitSet ω x {u} = {G' ω x}) →
      ∀ x, ∀ g ∈ rays ω x, u ∈ dir g → g = G' ω x := by
    intro ω hω hpre x g hg hug
    have := Prescribed.ray_mem_prefixLimitSet ω hω x g hg u hug
    rw [hpre x] at this
    exact this
  refine ⟨hD ▸ hruE, fun G hG => ?_, ?_⟩
  · filter_upwards [hcore, Prescribed.fixed_slope_uniqueness_extreme P hP μ hμ ru hruE G hG,
      Prescribed.isCanonicalFamily_busemannLinearTo P G' ru hG'] with ω hc huniq hlin x g hg hug
    obtain ⟨hω, hpre, -, hrays, -⟩ := hc
    rw [heq ω hω hpre x g hg hug, huniq x (G' ω x) (hrays x) (hlin x)]
    exact ⟨0, 0, fun k => rfl⟩
  · filter_upwards [hcore] with ω hc
    obtain ⟨hω, hpre, hfin, hrays, hcoal⟩ := hc
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, g, h, hg, hh, hdisj, hug, huh⟩
      rw [heq ω hω hpre x g hg hug] at hdisj
      rw [heq ω hω hpre y h hh huh] at hdisj
      obtain ⟨i, j, hij⟩ := hcoal x y
      exact Set.disjoint_left.1 hdisj ⟨i + 0, rfl⟩ ⟨j + 0, (hij 0).symm⟩
    · rintro ⟨g, hbg, hug⟩
      have hend : IsRepresentedEnd ω (G' ω) := ⟨hrays, hcoal⟩
      have harm := Prescribed.not_coalesce_bigeodesic_arm ω hω (G' ω) hend hfin g hbg 0
      rcases mem_dir_arm_of_mem_biDir g u hug with hup | hlow
      · have h1 := heq ω hω hpre (g 0) _ (Bigeo.upperArm_mem_rays hbg) hup
        apply harm.1
        have : (fun k : ℕ => g (0 + (k : ℤ))) = Bigeo.upperArm g := by
          funext k
          simp [Bigeo.upperArm]
        rw [this, h1]
        exact ⟨0, 0, fun k => rfl⟩
      · have h1 := heq ω hω hpre (g 0) _ (Bigeo.lowerArm_mem_rays hbg) hlow
        apply harm.2
        have : (fun k : ℕ => g (0 - (k : ℤ))) = Bigeo.lowerArm g := by
          funext k
          simp [Bigeo.lowerArm]
        rw [this, h1]
        exact ⟨0, 0, fun k => rfl⟩

end AhlbergHoffman.A2.Prescribed.Main
