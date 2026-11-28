/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.ShiftZpow
public import AhlbergHoffman.A2.Shape.Ergodic

/-!
# The shift action of `ℤ²`

The two generators `Shape.shift (1, 0)` and `Shape.shift (0, 1)` of the shift action (the
measurable equivalences behind `θ_{(1,0)}` and `θ_{(0,1)}`, see `latticeShift_eq_shift`):

* `T₁^i T₂^j = θ_{(i,j)}` (the action property `θ_a θ_b = θ_{a+b}`);
* a set invariant under the two generators is invariant under every shift (so the jointly
  invariant sets of the generators are trivial under full-group ergodicity);
* full-group ergodicity for functions: a function invariant almost everywhere under every
  `θ_z` is almost everywhere constant;
* `f_z(ω) = f_0(θ_z ω)` for `f_z = vertexWeight · z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- `T₁^i (T₂^j ω) = θ_{(i, j)} ω` for the generators `T₁ = θ_{(1,0)}` and
`T₂ = θ_{(0,1)}`. -/
theorem zpow_shift_apply (i j : ℤ) (ω : Config) :
    ((Shape.shift (1, 0)).toEquiv ^ i) (((Shape.shift (0, 1)).toEquiv ^ j) ω) =
      latticeShift (i, j) ω := by
  rw [zpow_shift_apply', zpow_shift_apply', Shape.shift_shift, latticeShift_eq_shift]
  have h : j • ((0 : ℤ), (1 : ℤ)) + i • ((1 : ℤ), (0 : ℤ)) = (i, j) := by
    ext <;> simp
  rw [h]

/-- A set invariant under the two generators is invariant under every shift `θ_z`. -/
theorem latticeShift_preimage_eq_of_generators {s : Set Config}
    (h₁ : Shape.shift (1, 0) ⁻¹' s = s) (h₂ : Shape.shift (0, 1) ⁻¹' s = s) (z : ℤ × ℤ) :
    latticeShift z ⁻¹' s = s := by
  have hz : latticeShift z = ⇑((Shape.shift (1, 0)).toEquiv ^ z.1) ∘
      ⇑((Shape.shift (0, 1)).toEquiv ^ z.2) := by
    funext ω
    exact (zpow_shift_apply z.1 z.2 ω).symm
  rw [hz, preimage_comp, zpow_preimage_eq (σ := (Shape.shift (1, 0)).toEquiv) h₁ z.1,
    zpow_preimage_eq (σ := (Shape.shift (0, 1)).toEquiv) h₂ z.2]

/-- **Full-group ergodicity for functions**: under `IsTranslationErgodic P`, a
measurable function invariant almost everywhere under every shift is almost everywhere constant. -/
theorem exists_ae_eq_const_of_latticeShift {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {g : Config → ℝ} (hg : Measurable g)
    (hinv : ∀ z : ℤ × ℤ, g ∘ latticeShift z =ᵐ[P] g) :
    ∃ c : ℝ, g =ᵐ[P] fun _ => c := by
  refine exists_ae_eq_const_of_jointlyInvariant (T₁ := Shape.shift (1, 0))
    (T₂ := Shape.shift (0, 1)) (hP.1.measurePreserving_shift (1, 0))
    (hP.1.measurePreserving_shift (0, 1)) ?_ ?_ hg ?_ ?_
  · intro ω
    rw [Shape.shift_shift, Shape.shift_shift, add_comm]
  · intro s hs hs₁ hs₂
    exact hP.2 s hs (latticeShift_preimage_eq_of_generators hs₁ hs₂)
  · have h := hinv (1, 0)
    rwa [latticeShift_eq_shift] at h
  · have h := hinv (0, 1)
    rwa [latticeShift_eq_shift] at h

/-- `f_0(θ_z ω) = f_z(ω)`: the weights at the origin of the shifted configuration are the
weights at `z`. -/
theorem vertexWeight_latticeShift (z : ℤ × ℤ) (ω : Config) :
    vertexWeight (latticeShift z ω) 0 = vertexWeight ω z := by
  simp only [vertexWeight, latticeShift, edgeTranslate_hEdge, edgeTranslate_vEdge, zero_add,
    zero_sub, neg_add_eq_sub]

end AhlbergHoffman.A2
