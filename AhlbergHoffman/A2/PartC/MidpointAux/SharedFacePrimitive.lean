/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.Statements.ContactArc

/-! # The axial and diagonal normals of the contact-width fact are primitive -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

theorem exists_primitive_pos_on_contactArc (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ)
    (hA18 : ∃ n : ℤ × ℤ,
      n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} :
        Set (ℤ × ℤ)) ∧ ∀ u ∈ contactArc μ r,
          0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
      ∀ u ∈ contactArc μ r, 0 < (ξ.1 : ℝ) * u 0 + (ξ.2 : ℝ) * u 1 := by
  obtain ⟨n, hn, hpos⟩ := hA18
  refine ⟨n, ?_, hpos⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [IsPrimitiveVec]

end AhlbergHoffman.A2.PartC
