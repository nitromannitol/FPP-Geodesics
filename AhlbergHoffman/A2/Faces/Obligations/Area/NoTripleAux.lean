/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceArea
public import AhlbergHoffman.A2.Faces.Obligations.Colors.AreaPerm

/-!
# Helpers for `false_of_faceSup_eq_zero_of_three_ends`

Three pairwise non-coalescing represented ends are in one of the two counterclockwise orders, so the
three-colour area of their potentials on a face is at most the face supremum of any collection that
contains them.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- The ray `H i 0` of a represented end is a geodesic ray rooted at its own start. -/
theorem noTriple_mem_rays_root {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (h : IsRepresentedEnd ω H) : H 0 ∈ rays ω (H 0 0) := by
  rw [h.apply_zero 0]
  exact h.mem_rays 0

/-- A counterclockwise triple of pairwise non-coalescing rays is a counterclockwise end list. -/
theorem noTriple_isCCWEndList_triple {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₁₂ : ¬ Coalesce g₁ g₂)
    (h₂₃ : ¬ Coalesce g₂ g₃) (h₁₃ : ¬ Coalesce g₁ g₃) (hccw : EndsCCW g₁ g₂ g₃) :
    IsCCWEndList [g₁, g₂, g₃] := by
  refine ⟨by simp [h₁₂, h₂₃, h₁₃], fun i j k hij hjk hk => ?_⟩
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl : k = 2 := by omega
  exact hccw

/-- A face with positive three-colour area of three pairwise non-coalescing represented ends of a
collection contradicts the vanishing of the face supremum on that face. -/
theorem noTriple_false_of_faceArea_pos (ω : Config) (hω : IsMetricConfig ω)
    {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (i j k : ι) (hij : ¬ Coalesce (H i 0) (H j 0)) (hjk : ¬ Coalesce (H j 0) (H k 0))
    (hik : ¬ Coalesce (H i 0) (H k 0)) (c : ℤ × ℤ) (hzero : faceSup ω H B (unitFace c) = 0)
    (hpos : 0 < faceArea (B i 0) (B j 0) (B k 0) (unitFace c)) : False := by
  have hr : ∀ i, H i 0 ∈ rays ω (H i 0 0) := fun i => noTriple_mem_rays_root (hH i)
  rcases PartA.endsCCW_or_endsCCW hω (hr i) (hr j) (hr k) hij hjk hik with hccw | hccw
  · have hl := noTriple_isCCWEndList_triple hij hjk hik hccw
    have h1 := le_faceSup ω H B (unitFace c) [i, j, k] hl
    have h2 := faceArea_eq_listSum ω hω (H i) (H j) (H k) (B i) (B j) (B k) (hH i) (hH j) (hH k)
      (hB i) (hB j) (hB k) hccw c
    rw [h2] at hpos
    exact lt_irrefl 0 (hpos.trans_le (hzero ▸ h1))
  · have hl := noTriple_isCCWEndList_triple hik (fun h => hjk (PartA.coalesce_symmetric h)) hij hccw
    have h1 := le_faceSup ω H B (unitFace c) [i, k, j] hl
    have h2 := faceArea_eq_listSum ω hω (H i) (H k) (H j) (B i) (B k) (B j) (hH i) (hH k) (hH j)
      (hB i) (hB k) (hB j) hccw c
    have h3 : faceArea (B i 0) (B k 0) (B j 0) (unitFace c) =
        faceArea (B i 0) (B j 0) (B k 0) (unitFace c) :=
      faceArea_perm ![B i 0, B j 0, B k 0] (Equiv.swap 1 2) (unitFace c)
    rw [← h3, h2] at hpos
    exact lt_irrefl 0 (hpos.trans_le (hzero ▸ h1))

end AhlbergHoffman.A2.Faces
