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
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import Mathlib.Topology.Separation.Lemmas

/-!
# Every ray is directed to a corner, belongs to a nontrivial face group, or has a smooth singleton direction
Part IV, Section 3 (a ray with only corner accumulation directions tends to a single corner; the groups: corner, nontrivial-face, and the remaining ends with a single smooth direction with singleton contact).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Every ray is directed to a corner, belongs to a nontrivial face group, or has a smooth singleton direction**
(Part IV, Section 3). On a metric configuration, let `g` be a ray whose Busemann function is
asymptotically linear to a supporting form `ρ` with `dir g ⊆ contactArc μ ρ`. Then either `dir g = {u}` for a corner
direction `u`, or the contact arc of `ρ` is nontrivial and `g` has an accumulation direction that is not a corner, or
`ρ` is the only support at a smooth direction `u` with contact arc `{u}` and `dir g = {u}`. -/
theorem arm_corner_face_or_smoothSingleton (μ : PlaneNorm) (ω : Config) (hω : IsMetricConfig ω)
    (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω (g 0)) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ)
    (hdir : dir g ⊆ contactArc μ ρ) :
    (∃ u : Plane, IsCornerDirection μ u ∧ dir g = {u}) ∨
    ((contactArc μ ρ).Nontrivial ∧ ∃ v ∈ dir g, ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial) ∨
    (∃ u : Plane, contactArc μ ρ = {u} ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {ρ} ∧ dir g = {u}) := by
  classical
  obtain ⟨hne, -, hconn⟩ :=
    AhlbergHoffman.A2.PartA.dir_nonempty_isCompact_isConnected_aux hω hg
  by_cases hall : ∀ v ∈ dir g, IsCornerDirection μ v
  · left
    have hsub : dir g ⊆ {u : Plane | IsCornerDirection μ u} := fun v hv => hall v hv
    have hcount := AhlbergHoffman.A2.Prescribed.countable_setOf_isCornerDirection μ
    have hss : (dir g).Subsingleton :=
      (Set.Countable.isTotallyDisconnected (Set.Countable.mono hsub hcount)) (dir g) subset_rfl
        hconn.isPreconnected
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hall u hu, hss.eq_singleton_of_mem hu⟩
  · right
    push Not at hall
    obtain ⟨v, hv, hvc⟩ := hall
    have hvarc : v ∈ contactArc μ ρ := hdir hv
    have hv1 : ‖v‖ = 1 := hv.1
    have hμv : μ.1 v ≠ 0 := fun h => by
      have h0 := μ.2 v h
      rw [h0] at hv1
      simp at hv1
    have hμp : μ.1 ((μ.1 v)⁻¹ • v) = 1 := by
      rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg _ _)]
      exact inv_mul_cancel₀ hμv
    have hnc : ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial := fun hnt => hvc ⟨hv1, hμp, hnt⟩
    by_cases hnt : (contactArc μ ρ).Nontrivial
    · exact Or.inl ⟨hnt, v, hv, hnc⟩
    · right
      have hss : (contactArc μ ρ).Subsingleton := Set.not_nontrivial_iff.1 hnt
      have hcarc : contactArc μ ρ = {v} := hss.eq_singleton_of_mem hvarc
      have hdirv : dir g = {v} :=
        Set.Subset.antisymm (hcarc ▸ hdir) (Set.singleton_subset_iff.2 hv)
      refine ⟨v, hcarc, ?_, hdirv⟩
      have hρmem : ρ ∈ supportSet μ ((μ.1 v)⁻¹ • v) := by
        refine ⟨hρ, ?_⟩
        rw [map_smul, smul_eq_mul, ← hvarc.2]
        exact inv_mul_cancel₀ hμv
      exact (Set.not_nontrivial_iff.1 hnc).eq_singleton_of_mem hρmem

end AhlbergHoffman.A2.EndBoundary
