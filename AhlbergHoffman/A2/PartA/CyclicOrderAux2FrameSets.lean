/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Frames
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerEnds
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Finite intersections and contact direction sets under lattice frame changes
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

open R418

theorem finite_range_inter_frame (F : Frame) {a b : ℕ → ℤ × ℤ}
    (h : (range a ∩ range b).Finite) :
    (range (F.R ∘ a) ∩ range (F.R ∘ b)).Finite := by
  rw [Set.range_comp, Set.range_comp, ← Set.image_inter F.injective]
  exact h.image F.R

theorem dir_frame_ne_singleton (F : Frame) {c : ℕ → ℤ × ℤ} {p : Plane}
    (h : dir c ≠ {p}) : dir (F.R ∘ c) ≠ {frameCoordinates F p} := by
  rw [dir_frame, ← image_singleton]
  exact fun he => h ((frameCoordinates F).injective.image_injective he)

theorem not_antipodal_mem_contactArc {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    {u : Plane} (hu : u ∈ contactArc μ r) : -u ∉ contactArc μ r := by
  intro hneg
  have hu0 : u ≠ 0 := by intro he; have h := hu.1; rw [he, norm_zero] at h; norm_num at h
  have hm := Convex.pos_of_ne_zero μ.2 hu0
  have he := hneg.2
  rw [map_neg_eq_map, map_neg] at he
  linarith only [hu.2, he, hm]

theorem not_vertical_pair_frame_dir (F : Frame) {c : ℕ → ℤ × ℤ}
    {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hc : dir c ⊆ contactArc μ r) :
    ¬(Convex.e1 ∈ dir (F.R ∘ c) ∧ -Convex.e1 ∈ dir (F.R ∘ c)) := by
  rw [dir_frame]
  rintro ⟨⟨u, hu, he⟩, ⟨v, hv, he'⟩⟩
  have hvu : v = -u := by
    apply (frameCoordinates F).injective
    rw [map_neg, he, he']
  exact not_antipodal_mem_contactArc (hc hu) (hvu ▸ hc hv)

end AhlbergHoffman.A2.PartA
