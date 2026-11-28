/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Colors.ColourBlocks
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceIndexAux

/-!
# Equation `eq:face-index`
Part II, Section 5.1 (eq:face-index).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Equation `eq:face-index`** (Part II, Section 5.1). Let `H 0, H 1, H 2` be represented ends in
counterclockwise order, with Busemann functions `B i`, and let every vertex of the unit face `unitFace z` have a
strict winning colour among the offset scores `B i 0 + c i`. Then along the counterclockwise boundary of the face
the signed number of `0 → 1` transitions is `1` if all three colours occur on the face and `0` otherwise. -/
theorem signedTransitions_unitFace_eq (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hccw : EndsCCW (H 0 0) (H 1 0) (H 2 0))
    (S : Fin 3 → ℤ × ℤ → ℝ) (c : Fin 3 → ℝ) (hS : ∀ i w, S i w = B i 0 w + c i)
    (col : ℤ × ℤ → Fin 3) (z : ℤ × ℤ) (hcol : ∀ w ∈ unitFace z, IsStrictColor S (col w) w) :
    (HasThreeStrictColors S (unitFace z) → signedTransitions col 0 1 (unitFace z) = 1) ∧
      (¬ HasThreeStrictColors S (unitFace z) → signedTransitions col 0 1 (unitFace z) = 0) := by
  have key : ∀ wi wj wk : ℤ × ℤ,
      [wi, wj, wk].Sublist [z, z + (1, 0), z + (1, 1), z + (0, 1)] → col wi ≠ col wj →
      col wj ≠ col wk → col wi ≠ col wk → col wj = col wi + 1 ∧ col wk = col wj + 1 := by
    intro wi wj wk hsub
    rw [← unitFace_eq] at hsub
    exact faceIndexAux_corner_colours ω hω H B hH hB hccw S c hS col z wi wj wk hsub
      (hcol wi (hsub.subset (by simp))) (hcol wj (hsub.subset (by simp)))
      (hcol wk (hsub.subset (by simp)))
  have hex : HasThreeStrictColors S (unitFace z) ↔
      ∀ k : Fin 3, ∃ w ∈ unitFace z, col w = k := by
    constructor
    · intro h k
      obtain ⟨w, hw, hk⟩ := h k
      exact ⟨w, hw, (hcol w hw).eq hk⟩
    · intro h k
      obtain ⟨w, hw, rfl⟩ := h k
      exact ⟨w, hw, hcol w hw⟩
  have hmain := signedTransitions_of_cyclic_colour_order col z (z + (1, 0)) (z + (1, 1))
    (z + (0, 1))
    (fun h1 h2 h3 => key _ _ _
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))) h1 h2 h3)
    (fun h1 h2 h3 => key _ _ _
      (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))) h1 h2 h3)
    (fun h1 h2 h3 => key _ _ _
      (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ .slnil)))) h1 h2 h3)
    (fun h1 h2 h3 => key _ _ _
      (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ .slnil)))) h1 h2 h3)
  rw [← unitFace_eq] at hmain
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hmain]
    split_ifs with hh
    · rfl
    · exact absurd (hex.mp h) hh
  · rw [hmain]
    split_ifs with hh
    · exact absurd (hex.mpr hh) h
    · rfl

end AhlbergHoffman.A2.Faces
