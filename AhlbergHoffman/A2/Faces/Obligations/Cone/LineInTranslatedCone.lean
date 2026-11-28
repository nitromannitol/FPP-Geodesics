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
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Directions
public import AhlbergHoffman.A2.Faces.Obligations.Cone.ComplementConnected
public import AhlbergHoffman.A2.Faces.Obligations.Cone.LineInTranslatedConeAux

/-!
# A translated cone contains the line, and the sites outside it lie on one side
Part IV, Section 4 (the a, b tails are eventually strictly inside C with a fixed angular margin; translating its vertex sufficiently far backwards gives a cone containing the remaining vertices; the exterior end has late vertices outside; so the side U away from E lies in the cone).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A translated cone contains the line, and the sites outside it lie on one side** (Part IV, Section 4). On a metric configuration, let `Rm, Rp` be distinct geodesic rays from a common root whose
accumulation directions lie in the interior of a closed convex cone `C` (on which some linear form is positive away from
`0`), and `E` a ray with an accumulation direction outside `C`. Then some translate `p + C` of the cone contains the whole
line through `Rm` and `Rp`, `E` has infinitely many vertices outside it, and all sites outside it lie on one side of the
line. -/
theorem exists_translatedCone_side (ω : Config) (hω : IsMetricConfig ω) {x : ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) (hE : E ∈ rays ω (E 0))
    (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C) (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (ρ₀ : Plane →L[ℝ] ℝ) (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x)
    (hdm : dir Rm ⊆ interior C) (hdp : dir Rp ⊆ interior C) (hEout : ∃ v ∈ dir E, v ∉ C) :
    ∃ p : Plane, (∀ j : ℤ, toPlane (Planar.lineOfRays Rm Rp j) - p ∈ C) ∧
      (∃ᶠ k in atTop, toPlane (E k) - p ∉ C) ∧
      ((∀ z : ℤ × ℤ, toPlane z - p ∉ C → Planar.IsLeftOf (Planar.lineOfRays Rm Rp) z) ∨
        (∀ z : ℤ × ℤ, toPlane z - p ∉ C → Planar.IsRightOf (Planar.lineOfRays Rm Rp) z)) := by
  classical
  have hRm' := Glue.isRay_planar hω.1 hRm.2
  have hRp' := Glue.isRay_planar hω.1 hRp.2
  have hE' := Glue.isRay_planar hω.1 hE.2
  have hroot : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hline : Planar.IsLine Planar.squareLattice (Planar.lineOfRays Rm Rp) :=
    Planar.isLine_lineOfRays hRm' hRp' hroot (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  -- the far points of both rays lie in `C`
  obtain ⟨N, hN⟩ := ((lineInCone_eventually_toPlane_mem hCk hRm'.injective hdm).and
    (lineInCone_eventually_toPlane_mem hCk hRp'.injective hdp)).exists_forall_of_atTop
  -- the finitely many early points are bounded
  set R : ℝ := ∑ k ∈ Finset.range N, (‖toPlane (Rm k)‖ + ‖toPlane (Rp k)‖) with hRdef
  have hRle : ∀ k < N, ‖toPlane (Rm k)‖ ≤ R ∧ ‖toPlane (Rp k)‖ ≤ R := by
    intro k hk
    have h := Finset.single_le_sum (f := fun k => ‖toPlane (Rm k)‖ + ‖toPlane (Rp k)‖)
      (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_range.mpr hk)
    exact ⟨by linarith [norm_nonneg (toPlane (Rp k))], by linarith [norm_nonneg (toPlane (Rm k))]⟩
  -- an interior direction
  obtain ⟨e, he⟩ := (PartA.dir_nonempty_isCompact_isConnected_of_planar_ray hRm').1
  have heint : e ∈ interior C := hdm he
  obtain ⟨T, hT0, hT⟩ := lineInCone_exists_push hCk heint R
  have hTe : T • e ∈ C := hCk e (interior_subset heint) T hT0
  have hRmC : ∀ k, toPlane (Rm k) + T • e ∈ C := by
    intro k
    by_cases hk : N ≤ k
    · exact lineInCone_add_mem hCv hCk (hN k hk).1 hTe
    · exact hT _ (hRle k (not_le.mp hk)).1
  have hRpC : ∀ k, toPlane (Rp k) + T • e ∈ C := by
    intro k
    by_cases hk : N ≤ k
    · exact lineInCone_add_mem hCv hCk (hN k hk).2 hTe
    · exact hT _ (hRle k (not_le.mp hk)).2
  have hsub : ∀ z : ℤ × ℤ, toPlane z - (-(T • e)) ∈ C ↔ toPlane z + T • e ∈ C := by
    intro z; rw [sub_neg_eq_add]
  have hlineC : ∀ j : ℤ, toPlane (Planar.lineOfRays Rm Rp j) - (-(T • e)) ∈ C := by
    intro j
    rw [hsub]
    rcases Planar.range_lineOfRays_subset Rm Rp ⟨j, rfl⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]; exact hRmC k
    · rw [← hk]; exact hRpC k
  obtain ⟨v, hv, hvC⟩ := hEout
  have hfreq : ∃ᶠ k in atTop, toPlane (E k) - (-(T • e)) ∉ C := by
    simp only [hsub]
    exact lineInCone_frequently_notMem hCc hCk hE' hv hvC (T • e)
  refine ⟨-(T • e), hlineC, hfreq, ?_⟩
  obtain ⟨k0, hk0⟩ := hfreq.exists
  have hnot_line : ∀ z : ℤ × ℤ, toPlane z - (-(T • e)) ∉ C →
      z ∉ Set.range (Planar.lineOfRays Rm Rp) := by
    rintro z hz ⟨j, rfl⟩
    exact hz (hlineC j)
  have hwalk : ∀ z : ℤ × ℤ, toPlane z - (-(T • e)) ∉ C →
      ∃ w : Planar.squareLattice.Walk (E k0) z,
        ∀ v ∈ w.support, v ∉ Set.range (Planar.lineOfRays Rm Rp) := by
    intro z hz
    obtain ⟨w, hw⟩ := exists_walk_avoiding_cone C hCc hCv hCk ρ₀ hρ₀ (-(T • e)) (E k0) z hk0 hz
    exact ⟨w, fun v hv => hnot_line v (hw v hv)⟩
  rcases Planar.isLeftOf_or_isRightOf hline (hnot_line _ hk0) with h | h
  · left
    intro z hz
    obtain ⟨w, hw⟩ := hwalk z hz
    exact h.of_walk w hw
  · right
    intro z hz
    obtain ⟨w, hw⟩ := hwalk z hz
    exact h.of_walk w hw

end AhlbergHoffman.A2.Faces
