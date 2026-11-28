/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Side

/-! # Open neighborhoods of excluded directions -/

@[expose] public section

open Set Filter AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

open InnerCone

theorem exists_raySegments_gap {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    {c : Plane} (hc : c ∉ dir g) :
    ∃ δ > 0, ∃ B : ℝ, ∀ p ∈ raySegments g, B < ‖p‖ → δ ≤ dist (normalize p) c := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isCompact_dir g).isClosed.isOpen_compl c hc
  let O := (Metric.closedBall c (ε / 2))ᶜ
  have hO : IsOpen O := Metric.isClosed_closedBall.isOpen_compl
  have hdir : dir g ⊆ O := by
    intro u hu huc
    have hh : dist u c ≤ ε / 2 := huc
    have hlt : dist u c < ε := by linarith only [hh, hε]
    exact hball hlt hu
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∉ Metric.ball c (ε / 2) :=
    ((ray_tendsto_dir hω hg).eventually (hO.mem_nhdsSet.mpr hdir)).mono
      (fun k hk hkb => hk (Metric.ball_subset_closedBall hkb))
  obtain ⟨B, hB⟩ := exists_avoid_raySegments hg.2.1 (by positivity : 0 < ε / 2) hev
  refine ⟨ε / 2 / 2, by positivity, B, hB⟩

/-- A direction outside both boundary direction sets and strictly between the reversed ends
has an open neighborhood containing no sufficiently distant point of the wedge. -/
theorem exists_exclusion_neighborhood {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {c : Plane} (hcm : c ∉ dir Rm) (hcp : c ∉ dir Rp)
    (hsep : ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ArgCCW (complexOfPlane b) (complexOfPlane c) (complexOfPlane a)) :
    ∃ (U : Set Plane) (R : ℝ), IsOpen U ∧ c ∈ U ∧
      ∀ z : ℤ × ℤ, R < ‖toPlane z‖ → unitDir z ∈ U →
        z ∉ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  obtain ⟨η, hη, K, horder⟩ := exists_separated_neighborhood hω hRm hRp hsep
  obtain ⟨δm, hδm, Bm, hBm⟩ := exists_raySegments_gap hω hRm hcm
  obtain ⟨δp, hδp, Bp, hBp⟩ := exists_raySegments_gap hω hRp hcp
  let ε := min η (min (2 * δm) (2 * δp))
  have hε : 0 < ε := lt_min hη (lt_min (by positivity) (by positivity))
  let B := max Bm Bp
  have hgap : ∀ p ∈ raySegments Rp ∪ raySegments Rm, B < ‖p‖ →
      ε / 2 ≤ dist (normalize p) c := by
    intro p hp hfar
    rcases hp with hp | hp
    · have hh := hBp p hp ((le_max_right _ _).trans_lt hfar)
      have he : ε ≤ 2 * δp := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hh, he]
    · have hh := hBm p hp ((le_max_left _ _).trans_lt hfar)
      have he : ε ≤ 2 * δm := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hh, he]
  let R := max (B + 2) (16 / ε + 2)
  refine ⟨Metric.ball c (ε / 8), R, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  intro z hzfar hzdir hzW
  have hne : Rm ≠ Rp := hext.left_ne_right.symm
  have hnotLeft : ¬ IsLeftOf (lineOfRays Rp Rm) z :=
    not_isLeftOf_of_radial_gap hω hRp hRm hne.symm hε
      (fun i hi j hj d hd => horder j hj i hi d
        (Metric.ball_subset_ball (min_le_left _ _) hd)) hgap hzfar hzdir
  have hnotRay (g : ℕ → ℤ × ℤ) (hg : g = Rm ∨ g = Rp) : z ∉ range g := by
    rintro ⟨k, rfl⟩
    have hmem : toPlane (g k) ∈ raySegments Rp ∪ raySegments Rm := by
      have hh : toPlane (g k) ∈ raySegments g := mem_iUnion.mpr ⟨k, left_mem_segment ℝ _ _⟩
      rcases hg with rfl | rfl
      · exact Or.inr hh
      · exact Or.inl hh
    have hfar : B < ‖toPlane (g k)‖ := by
      have hh := (le_max_left (B + 2) (16 / ε + 2)).trans_lt hzfar
      linarith only [hh]
    have hdist := hgap _ hmem hfar
    have hlt : dist (normalize (toPlane (g k))) c < ε / 8 := hzdir
    linarith only [hdist, hlt, hε]
  rcases (mem_wedge_iff_of_endsCCW hω hRm hRp hE hext z).mp hzW with hz | hz | hz
  · exact hnotRay Rm (Or.inl rfl) hz
  · exact hnotRay Rp (Or.inr rfl) hz
  · exact hnotLeft (left_of_right_swap (hRm.1.trans hRp.1.symm) hne hz)

end AhlbergHoffman.A2.PartC.OuterConeArcs
