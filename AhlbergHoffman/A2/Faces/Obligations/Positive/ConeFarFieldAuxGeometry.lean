/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Separation of a connected arc from an exterior direction -/

public section

open Set
open scoped Pointwise

namespace AhlbergHoffman.A2.Faces

/-- Projection of an arc in a strict hemisphere onto its affine section. -/
@[expose] noncomputable def coneFarField_section (w u : Plane) : Plane :=
  (inner ℝ w u)⁻¹ • u

private theorem coneFarField_section_inner {w u : Plane} (hu : 0 < inner ℝ w u) :
    inner ℝ w (coneFarField_section w u) = 1 := by
  simp [coneFarField_section, inner_smul_right, ne_of_gt hu]

private theorem coneFarField_frame_injective {w p q : Plane} (hw : ‖w‖ = 1)
    (h1 : inner ℝ w p = inner ℝ w q)
    (h2 : inner ℝ (Convex.rot w) p = inner ℝ (Convex.rot w) q) : p = q := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  rw [Convex.expand hw0 p, Convex.expand hw0 q, h1, h2]

/-- The affine section of a connected hemisphere arc is convex. -/
theorem coneFarField_section_convex {S : Set Plane} (hSc : IsConnected S)
    {w : Plane} (hw : ‖w‖ = 1) (hSw : ∀ u ∈ S, 0 < inner ℝ w u) :
    Convex ℝ (coneFarField_section w '' S) := by
  let T := coneFarField_section w '' S
  have hcont : ContinuousOn (coneFarField_section w) S :=
    ((continuous_const.inner continuous_id).continuousOn.inv₀
      (fun u hu => ne_of_gt (hSw u hu))).smul continuousOn_id
  have hTc : IsConnected T := hSc.image _ hcont
  have hL : ∀ p ∈ T, inner ℝ w p = 1 := by
    rintro p ⟨u, hu, rfl⟩
    exact coneFarField_section_inner (hSw u hu)
  have hM : Convex ℝ ((fun p : Plane => inner ℝ (Convex.rot w) p) '' T) :=
    (hTc.isPreconnected.image _ (continuous_const.inner continuous_id).continuousOn).convex
  intro p hp q hq a b ha hb hab
  obtain ⟨r, hr, he⟩ := hM ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ha hb hab
  have hMr : inner ℝ (Convex.rot w) r = inner ℝ (Convex.rot w) (a • p + b • q) := by
    simpa only [inner_add_right, inner_smul_right, smul_eq_mul] using he
  have hLr : inner ℝ w r = inner ℝ w (a • p + b • q) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hL r hr, hL p hp, hL q hq]
    simpa using hab.symm
  exact (coneFarField_frame_injective hw hLr hMr) ▸ hr

private theorem coneFarField_normalize_smul {u : Plane} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 < t) : ‖t • u‖⁻¹ • (t • u) = u := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one, smul_smul,
    inv_mul_cancel₀ (ne_of_gt ht), one_smul]

private theorem coneFarField_radial_closed {S : Set Plane} (hS : IsClosed S) :
    IsClosed {p : Plane | p = 0 ∨ ‖p‖⁻¹ • p ∈ S} := by
  have hc : ContinuousOn (fun p : Plane => ‖p‖⁻¹ • p) ({0}ᶜ : Set Plane) :=
    (continuous_norm.continuousOn.inv₀ (fun p hp => norm_ne_zero_iff.mpr hp)).smul continuousOn_id
  have ho := hc.isOpen_inter_preimage isClosed_singleton.isOpen_compl hS.isOpen_compl
  have he : ({p : Plane | p = 0 ∨ ‖p‖⁻¹ • p ∈ S})ᶜ =
      ({0}ᶜ : Set Plane) ∩ (fun p : Plane => ‖p‖⁻¹ • p) ⁻¹' Sᶜ := by
    ext p
    simp
  exact isOpen_compl_iff.mp (he ▸ ho)

/-- A unit direction outside a compact connected hemisphere arc has a linear form
strictly positive on the whole arc and strictly negative on that direction. -/
theorem coneFarField_separate {S : Set Plane} (hS : IsCompact S)
    (hS1 : ∀ u ∈ S, ‖u‖ = 1) (hSc : IsConnected S) {w : Plane} (hw : ‖w‖ = 1)
    (hSw : ∀ u ∈ S, 0 < inner ℝ w u) {v : Plane} (hv : ‖v‖ = 1) (hvS : v ∉ S) :
    ∃ f : Plane →L[ℝ] ℝ, (∀ u ∈ S, 0 < f u) ∧ f v < 0 := by
  let T := coneFarField_section w '' S
  let K := (ConvexCone.hull ℝ T).closure
  have hKsub : (K : Set Plane) ⊆ {p : Plane | p = 0 ∨ ‖p‖⁻¹ • p ∈ S} := by
    apply closure_minimal ?_ (coneFarField_radial_closed hS.isClosed)
    intro p hp
    obtain ⟨t, ht, q, ⟨u, hu, rfl⟩, rfl⟩ :=
      (ConvexCone.mem_hull_of_convex (coneFarField_section_convex hSc hw hSw)).mp hp
    right
    change ‖t • ((inner ℝ w u)⁻¹ • u)‖⁻¹ • (t • ((inner ℝ w u)⁻¹ • u)) ∈ S
    have he : t • ((inner ℝ w u)⁻¹ • u) = (t * (inner ℝ w u)⁻¹) • u :=
      (mul_smul _ _ _).symm
    rw [he,
      coneFarField_normalize_smul (hS1 u hu) (mul_pos ht (inv_pos.mpr (hSw u hu)))]
    exact hu
  have hSK : S ⊆ K := by
    intro u hu
    have hq : coneFarField_section w u ∈ ConvexCone.hull ℝ T :=
      ConvexCone.subset_hull ⟨u, hu, rfl⟩
    have hh := (ConvexCone.hull ℝ T).smul_mem (hSw u hu) hq
    have he : inner ℝ w u • coneFarField_section w u = u := by
      simp [coneFarField_section, smul_smul, ne_of_gt (hSw u hu)]
    exact subset_closure (he ▸ hh)
  have hKclosed : IsClosed (K : Set Plane) := isClosed_closure
  have hK0 : (0 : Plane) ∈ K :=
    ConvexCone.Pointed.of_nonempty_of_isClosed (hSc.nonempty.mono hSK) hKclosed
  have hvK : v ∉ K := by
    intro h
    rcases hKsub h with h | h
    · rw [h, norm_zero] at hv
      norm_num at hv
    · exact hvS (by simpa [hv] using h)
  obtain ⟨f, c, hfc, hc⟩ := geometric_hahn_banach_point_closed K.convex hKclosed hvK
  have hc0 : c < 0 := by simpa using hc 0 hK0
  have hfv : f v < 0 := hfc.trans hc0
  have hfS : ∀ u ∈ S, 0 ≤ f u := by
    intro u hu
    by_contra h
    have hfu : f u < 0 := lt_of_not_ge h
    let t := (1 - c) / (-f u)
    have ht : 0 < t := div_pos (by linarith) (by linarith)
    have hbound := hc (t • u) (K.smul_mem ht (hSK hu))
    rw [map_smul, smul_eq_mul] at hbound
    have he : t * f u = c - 1 := by dsimp [t]; field_simp [ne_of_lt hfu]; ring
    linarith
  let d : ℝ := -f v / (2 * (|inner ℝ w v| + 1))
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  let g : Plane →L[ℝ] ℝ := f + d • innerSL ℝ w
  refine ⟨g, ?_, ?_⟩
  · intro u hu
    change 0 < f u + d * inner ℝ w u
    exact add_pos_of_nonneg_of_pos (hfS u hu) (mul_pos hd (hSw u hu))
  · change f v + d * inner ℝ w v < 0
    have he : d * (2 * (|inner ℝ w v| + 1)) = -f v := by
      dsimp [d]
      exact div_mul_cancel₀ _ (by positivity)
    have hle : d * inner ℝ w v ≤ d * |inner ℝ w v| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hd.le
    nlinarith

end AhlbergHoffman.A2.Faces
