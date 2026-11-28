/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows

/-!
# A closed convex cone on which a compact set of forms is positive
Part IV, Section 3 (for each group choose a closed convex cone C of opening less than π containing its possible directions strictly inside, positive angular margin).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A closed convex cone on which a compact set of forms is positive** (Part IV, Section 3).
For a compact set `K` of linear forms and a compact set `D` of unit vectors on which every form of `K` is positive,
there is a closed convex cone `C` containing `D` in its interior on which every form of `K` is positive away from
`0`. -/
theorem exists_closedCone_pos_of_compact (K : Set (Plane →L[ℝ] ℝ)) (hK : IsCompact K) (D : Set Plane)
    (hD : IsCompact D) (hD1 : ∀ v ∈ D, ‖v‖ = 1) (hpos : ∀ ρ ∈ K, ∀ v ∈ D, 0 < ρ v) :
    ∃ C : Set Plane, IsClosed C ∧ Convex ℝ C ∧ (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) ∧
      D ⊆ interior C ∧ ∀ ρ ∈ K, ∀ x ∈ C, x ≠ 0 → 0 < ρ x := by
  classical
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ K, ∀ v ∈ D, 2 * δ ≤ ρ v := by
    by_cases hne : (K ×ˢ D).Nonempty
    · have hcont : Continuous fun p : (Plane →L[ℝ] ℝ) × Plane => p.1 p.2 := by fun_prop
      obtain ⟨p, hp, hmin⟩ := (hK.prod hD).exists_isMinOn hne hcont.continuousOn
      refine ⟨(p.1 p.2) / 2, ?_, ?_⟩
      · have := hpos p.1 hp.1 p.2 hp.2
        linarith
      · intro ρ hρ v hv
        have := isMinOn_iff.mp hmin (ρ, v) (show (ρ, v) ∈ K ×ˢ D from ⟨hρ, hv⟩)
        simp only at this
        linarith
    · refine ⟨1, one_pos, ?_⟩
      intro ρ hρ v hv
      exact absurd ⟨(ρ, v), hρ, hv⟩ hne
  refine ⟨{x | ∀ ρ ∈ K, δ * ‖x‖ ≤ ρ x}, ?_, ?_, ?_, ?_, ?_⟩
  · have h : {x : Plane | ∀ ρ ∈ K, δ * ‖x‖ ≤ ρ x} = ⋂ ρ ∈ K, {x : Plane | δ * ‖x‖ ≤ ρ x} := by
      ext x
      simp
    rw [h]
    exact isClosed_biInter fun ρ _ => isClosed_le (by fun_prop) (by fun_prop)
  · intro x hx y hy a b ha hb hab ρ hρ
    have h1 := hx ρ hρ
    have h2 := hy ρ hρ
    have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    show δ * ‖a • x + b • y‖ ≤ ρ (a • x + b • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hn hδ.le, mul_le_mul_of_nonneg_left h1 ha,
      mul_le_mul_of_nonneg_left h2 hb]
  · intro x hx t ht ρ hρ
    have h1 := hx ρ hρ
    show δ * ‖t • x‖ ≤ ρ (t • x)
    rw [norm_smul, Real.norm_of_nonneg ht, map_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ht]
  · intro v hv
    rw [mem_interior_iff_mem_nhds]
    have hev : ∀ᶠ x in 𝓝 v, ∀ ρ ∈ K, δ * ‖x‖ < ρ x := by
      refine hK.eventually_forall_of_forall_eventually
        (P := fun x ρ => δ * ‖x‖ < ρ x) ?_
      intro ρ hρ
      have hc1 : Continuous fun z : Plane × (Plane →L[ℝ] ℝ) => δ * ‖z.1‖ := by fun_prop
      have hc2 : Continuous fun z : Plane × (Plane →L[ℝ] ℝ) => z.2 z.1 := by fun_prop
      refine hc1.continuousAt.eventually_lt hc2.continuousAt ?_
      have := hδle ρ hρ v hv
      simp only [hD1 v hv]
      linarith
    exact Filter.mem_of_superset hev fun x hx ρ hρ => (hx ρ hρ).le
  · intro ρ hρ x hx hx0
    have h1 := hx ρ hρ
    have h2 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    exact lt_of_lt_of_le (mul_pos hδ h2) h1

end AhlbergHoffman.A2.Faces
