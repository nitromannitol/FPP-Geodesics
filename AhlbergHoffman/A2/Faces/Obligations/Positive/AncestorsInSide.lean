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
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Colors.StrictColourRay

/-!
# The `d`-vertices of the far side are ancestors of `d`-vertices of the line
Part II, Section 5.3 (prop:positive-area#side-V, #ancestors-of-line-vertices: every d-vertex of V follows its representative to the d-tail, hence is an ancestor of a d-vertex on the line); Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The `d`-vertices of the far side are ancestors of `d`-vertices of the line** (Part II, Section 5.3).
Let `ℓ` be a simple line with disjoint sides, `T` the side containing the late vertices of the `d`-ray and `V` the other
side. Every vertex `z` of `V` with strict colour `d` is an ancestor of a vertex `w` of the line with strict colour `d`. -/
theorem exists_ancestor_on_line_of_side (ω : Config) (_hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (S : Fin 3 → ℤ × ℤ → ℝ) (c : Fin 3 → ℝ) (hS : ∀ i w, S i w = B i 0 w + c i)
    (ℓ : ℤ → ℤ × ℤ) (_hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hsep : ∀ z, ¬ (Planar.IsLeftOf ℓ z ∧ Planar.IsRightOf ℓ z)) (V T : ℤ × ℤ → Prop)
    (hVT : (V = Planar.IsRightOf ℓ ∧ T = Planar.IsLeftOf ℓ) ∨
      (V = Planar.IsLeftOf ℓ ∧ T = Planar.IsRightOf ℓ))
    (htail : ∀ᶠ k in atTop, T (H 2 0 k)) (z : ℤ × ℤ) (hz : V z) (hzd : IsStrictColor S 2 z) :
    ∃ w ∈ range ℓ, IsStrictColor S 2 w ∧ z ∈ ancestors (H 2) w := by
  -- the colour `d` persists along the representative of `z`
  have hcol : ∀ k, IsStrictColor S 2 (H 2 z k) :=
    isStrictColor_along_representative ω H B hH hB S c hS 2 z hzd
  have hadj : ∀ k, Planar.squareLattice.Adj (H 2 z k) (H 2 z (k + 1)) := by
    obtain ⟨hg, -⟩ := (hH 2).isRay z
    intro k
    rw [← Planar.squareLattice_eq_fromRel.symm]
    exact hg k
  -- the representative of `z` coalesces with that of `0`, so it ends in `T`
  obtain ⟨i, j, hij⟩ := (hH 2).coalesce z 0
  obtain ⟨m, hm⟩ := ((tendsto_add_atTop_nat j).eventually htail).exists
  have hT : T (H 2 z (i + m)) := by
    rw [hij m, Nat.add_comm]
    exact hm
  -- the walk along the representative from `z` to the tail meets the line
  have h0 : H 2 z 0 = z := (hH 2).apply_zero z
  have hmeet : ∃ n, H 2 z n ∈ range ℓ := by
    by_contra hno
    simp only [not_exists] at hno
    have hp : ∀ v ∈ (Planar.seqWalk (H 2 z) hadj 0 (i + m)).support, v ∉ range ℓ := by
      intro v hv
      obtain ⟨n, -, rfl⟩ := (Planar.mem_support_seqWalk_iff _ _ 0 (i + m)).1 hv
      exact hno _
    rcases hVT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hz' : Planar.IsRightOf ℓ (H 2 z 0) := h0.symm ▸ hz
      have := hz'.of_walk _ hp
      rw [Nat.zero_add] at this
      exact hsep _ ⟨hT, this⟩
    · have hz' : Planar.IsLeftOf ℓ (H 2 z 0) := h0.symm ▸ hz
      have := hz'.of_walk _ hp
      rw [Nat.zero_add] at this
      exact hsep _ ⟨this, hT⟩
  obtain ⟨n, hn⟩ := hmeet
  exact ⟨H 2 z n, hn, hcol n, n, rfl⟩

end AhlbergHoffman.A2.Faces
