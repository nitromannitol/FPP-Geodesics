/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.CompareAuxDiagonalMain

/-!
# Equal-slope comparison in the eight lattice forward cones

The choice of a cone is left to the contact-width lemma (every contact arc lies in a strict forward cone
of an axial or diagonal integer normal), which is applied only in the main comparison proof.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418 R418.Equal

theorem isSupporting_of_family_slope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π) (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingRayFamily Q τ π G)
    {r : Plane →L[ℝ] ℝ} (hr : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (G ω 0) r) :
    IsSupporting μ r := by
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  obtain ⟨ω, hdir, hω, hgeo, hlin⟩ :=
    ((hE.ae_factor (rayb_supporting_direction_ae P μ hμ)).and
      (hmetric.and (hG.ae_mem_rays.and hr))).exists
  exact (hdir hω.1 (G ω 0) r (hgeo 0).2 hlin).1

theorem ae_forward_of_pos_on_contactArc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π) (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingRayFamily Q τ π G)
    {r : Plane →L[ℝ] ℝ} (hr : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (G ω 0) r)
    (n : ℤ × ℤ) (hn : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∀ᵐ ω ∂Q, ∀ x, Tendsto
      (fun k => n.1 * (G ω x k).1 + n.2 * (G ω x k).2) atTop atTop := by
  filter_upwards [hE.ae_factor (rayb_supporting_direction_ae P μ hμ), hmetric,
    hG.ae_mem_rays, hG.ae_coalesce, hr] with ω hdir hω hgeo hcoal hlin x
  obtain ⟨B, hB, hBr⟩ := hlin
  have hlinx : BusemannLinearTo (π ω) (G ω x) r :=
    ⟨B, IsBusemann.of_coalesce hB (hcoal 0 x), hBr⟩
  obtain ⟨hsupp, hdirs⟩ := hdir hω.1 (G ω x) r (hgeo x).2 hlinx
  have hDirected : IsDirectedIn (contactArc μ r) (G ω x) :=
    Deductions.isDirectedIn_of_dir_subset
      (Deductions.tendsto_cofinite_of_isRay hω.1 (hgeo x).2) hdirs
  have ht := tendsto_linear_atTop_of_directed (Convex.isCompact_contactArc r)
    (Convex.IsSupporting.contactArc_nonempty hsupp) hDirected
    (linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [linearOfPair_apply] using hn u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [linearOfPair_toPlane, Int.cast_add, Int.cast_mul] using ht

theorem ae_eq_of_common_slope_of_normal_forward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π) (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω))
    {A H : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : IsCoalescingRayFamily Q τ π A) (hH : IsCoalescingRayFamily Q τ π H)
    {r : Plane →L[ℝ] ℝ}
    (hrA : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (A ω 0) r)
    (hrH : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (H ω 0) r)
    (n : ℤ × ℤ)
    (hn : n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} :
      Set (ℤ × ℤ)))
    (hs : ∀ᵐ ω ∂Q, ∀ x,
      Tendsto (fun k => n.1 * (A ω x k).1 + n.2 * (A ω x k).2) atTop atTop ∧
      Tendsto (fun k => n.1 * (H ω x k).1 + n.2 * (H ω x k).2) atTop atTop) :
    ∀ᵐ ω ∂Q, ∀ x, A ω x = H ω x := by
  have axial (F : Frame) (hF : ∀ z : ℤ × ℤ, (F.R z).1 = n.1 * z.1 + n.2 * z.2) :
      ∀ᵐ ω ∂Q, ∀ x, A ω x = H ω x := by
    apply ae_eq_of_common_slope_of_forward hE hmetric F hA hH hrA hrH
    filter_upwards [hs] with ω h x
    exact ⟨(h x).1.congr (fun k => (hF _).symm),
      (h x).2.congr (fun k => (hF _).symm)⟩
  have diagonal (F : Frame)
      (hF : ∀ z : ℤ × ℤ, (F.R z).1 + (F.R z).2 = n.1 * z.1 + n.2 * z.2) :
      ∀ᵐ ω ∂Q, ∀ x, A ω x = H ω x := by
    apply ae_eq_of_common_slope_of_diagonal_forward hE hmetric F hA hH hrA hrH
    filter_upwards [hs, hA.ae_mem_rays, hH.ae_mem_rays] with ω h hAr hHr x
    have hAs : Tendsto (fun k => (compareDiagonal (F.R (A ω x k))).1) atTop atTop := by
      have hf := (h x).1.congr fun k => (hF _).symm
      have ht := (hf.atTop_add_atTop hf).atTop_add_atTop (hf.atTop_add_atTop hf)
      convert ht using 1
      funext k
      dsimp only [compareDiagonal]
      ring
    have hHs : Tendsto (fun k => (compareDiagonal (F.R (H ω x k))).1) atTop atTop := by
      have hf := (h x).2.congr fun k => (hF _).symm
      have ht := (hf.atTop_add_atTop hf).atTop_add_atTop (hf.atTop_add_atTop hf)
      convert ht using 1
      funext k
      dsimp only [compareDiagonal]
      ring
    exact ⟨compareDiagonalPath_tendsto (F.adj_comp (hAr x).2.1) hAs,
      compareDiagonalPath_tendsto (F.adj_comp (hHr x).2.1) hHs⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply axial Frame.std
    intro z
    simp [Frame.std]
  · apply axial Frame.std.turn.turn.turn
    intro z
    simp [Frame.std, Frame.turn, turnAdd]
  · apply axial Frame.std.turn.turn
    intro z
    simp [Frame.std, Frame.turn, turnAdd]
  · apply axial Frame.std.turn
    intro z
    simp [Frame.std, Frame.turn, turnAdd]
  · apply diagonal Frame.std
    intro z
    simp [Frame.std]
  · apply diagonal Frame.std.turn
    intro z
    simp [Frame.std, Frame.turn, turnAdd]
    ring
  · apply diagonal Frame.std.turn.turn.turn
    intro z
    simp [Frame.std, Frame.turn, turnAdd]
    ring
  · apply diagonal Frame.std.turn.turn
    intro z
    simp [Frame.std, Frame.turn, turnAdd]

end AhlbergHoffman.A2.PartA
