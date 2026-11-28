/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlopeAuxCone
public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlopeAuxAssembly
public import AhlbergHoffman.A2.Faces.Obligations.Positive.OuterLabelling
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.CalibratedContact
public import AhlbergHoffman.A2.Faces.Obligations.Colors.AreaPerm

/-!
# The common-slope positive area for an indexed triple (`exists_faceArea_pos_of_common_slope`)

Part II, Section 5.3, condition (b): three represented ends whose Busemann functions are all
linear to one supporting form `r`.  The direction sets lie in the contact arc of `r`, an arc in an
open half plane; cut the order at a half-line and relabel, then combine the common part with the
cone argument.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Common slope, indexed triple.**  Three pairwise non-coalescing represented ends with
Busemann functions all linear to one supporting form `r` give a unit face with positive area of
offsets with three strict colours. -/
lemma commonSlopeAux_main (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hne : ∀ i j : Fin 3, i ≠ j → ¬ Coalesce (H i 0) (H j 0))
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (hlin : ∀ i, Tendsto (fun y : ℤ × ℤ => |B i 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)) :
    ∃ c : ℤ × ℤ, 0 < faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace c) := by
  classical
  have hmet : IsMetricConfig ω := hω.1
  -- the directions lie in the contact arc
  have hdir : ∀ i, dir (H i 0) ⊆ contactArc μ r := fun i =>
    dir_subset_contactArc_of_calibrates μ ω hω (B i) (isCocycle_of_isBusemann (hB i))
      (isDominated_of_isBusemann (hB i)) r (hlin i) 0 (H i 0) ((hH i).mem_rays 0)
      (edgeChoice_calibrates (hH i) (hB i) 0)
  obtain ⟨hSc, w, δ, hw1, hδ, hSw⟩ := isConnected_contactArc_of_isSupporting μ r hr
  have hScomp : IsCompact (contactArc μ r) :=
    AhlbergHoffman.Convex.isCompact_contactArc (μ := μ.1) r
  -- cut the order at a half-line
  have hg : ∀ i, (fun k => H i 0 k) ∈ rays ω ((fun k => H i 0 k) 0) := fun i => by
    show H i 0 ∈ rays ω (H i 0 0)
    rw [(hH i).apply_zero 0]
    exact (hH i).mem_rays 0
  obtain ⟨σ, h, ε₀, hε₀, hhray, hfinh, hfar, hccw1, hccw2⟩ :=
    exists_halfLine_and_perm ω hmet (fun i => H i 0) hg hne (contactArc μ r) hScomp w
      (fun u hu => lt_of_lt_of_le hδ (hSw u hu)) hdir
  have hne' : ∀ i j : Fin 3, i ≠ j → ¬ Coalesce (H (σ i) 0) (H (σ j) 0) := fun i j hij =>
    hne _ _ (fun e => hij (σ.injective e))
  obtain ⟨c, hc⟩ := commonSlopeAux_exists_face ω hmet (fun i => H (σ i)) (fun i => B (σ i))
    (fun i => hH _) (fun i => hB _) (hne' 0 1 (by decide)) (hne' 1 2 (by decide))
    (hne' 0 2 (by decide))
    (fun x y S c col Rp V T hRpdef hRp hne hsplit hfinD hS hcol hWf hVT htail =>
      commonSlopeAux_finite_of_cone μ ω hω (fun i => H (σ i)) (fun i => B (σ i))
        (fun i => hH _) (fun i => hB _) r hr (hlin (σ 2)) (hdir (σ 0)) (hdir (σ 1)) hccw1 h hhray
        ε₀ hε₀ (hfinh (σ 0)) (hfinh (σ 1)) hfar hccw2 x y S c col Rp V T hRpdef hRp hne hsplit
        hfinD hS hcol hWf hVT htail)
  refine ⟨c, ?_⟩
  have hperm := faceArea_perm (fun i => B i 0) σ (unitFace c)
  have heq : faceArea (B (σ 0) 0) (B (σ 1) 0) (B (σ 2) 0) (unitFace c) =
      faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace c) := hperm
  rw [← heq]
  exact hc

end AhlbergHoffman.A2.Faces
