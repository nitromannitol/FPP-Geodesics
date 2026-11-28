/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Statements.HEdge
public import AhlbergHoffman.Statements.VEdge

/-!
# The A2 shape layer: basic definitions and the shift API

Helper definitions used in the statements of the shape results, and the relation of the shift
`latticeShift` to the shift `Shape.shift` of the A1 development.

* `vertexWeight ω z = f_z = ∑_{e ∋ z} ω_e`, the sum of the weights of the four edges at `z`
  (so that `f(ω) := ∑_{e ∋ 0} ω_e`);
* `square a L = a + [0, L)²`, the lattice square of side `L` with lower-left corner `a`
  (a translated lattice square of side `L`);
* `latticeShift_eq_shift`: `latticeShift z` is the function underlying `Shape.shift z`, so the
  shift lemmas of the A1 development apply to `θ_z`; `passageTime_latticeShift` is
  `T_{θ_z ω}(x, y) = T_ω(x + z, y + z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- `f_z = ∑_{e ∋ z} ω_e`, the sum of the weights of the four edges at `z`: `{z, z + (1, 0)}`,
`{z, z + (0, 1)}`, `{z - (1, 0), z}` and `{z - (0, 1), z}`. -/
noncomputable def vertexWeight (ω : Config) (z : ℤ × ℤ) : ℝ :=
  (ω (hEdge z) : ℝ) + ω (vEdge z) + ω (hEdge (z - (1, 0))) + ω (vEdge (z - (0, 1)))

/-- The lattice square `a + [0, L)²` of side `L`. -/
def square (a : ℤ × ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a.1 (a.1 + L) ×ˢ Finset.Ico a.2 (a.2 + L)

/-- The surface shift `θ_z` is the function underlying the shift `Shape.shift z` of the A1
development. -/
theorem latticeShift_eq_shift (z : ℤ × ℤ) : latticeShift z = ⇑(Shape.shift z) := by
  funext ω e
  rw [Shape.shift_apply_apply]
  rfl

/-- `T_{θ_z ω}(x, y) = T_ω(x + z, y + z)`. -/
theorem passageTime_latticeShift (z : ℤ × ℤ) (ω : Config) (x y : ℤ × ℤ) :
    passageTime (latticeShift z ω) x y = passageTime ω (x + z) (y + z) := by
  rw [latticeShift_eq_shift, Shape.passageTime_shift]

theorem measurable_latticeShift (z : ℤ × ℤ) : Measurable (latticeShift z) := by
  rw [latticeShift_eq_shift]
  exact (Shape.shift z).measurable

theorem latticeShift_latticeShift (a b : ℤ × ℤ) (ω : Config) :
    latticeShift b (latticeShift a ω) = latticeShift (a + b) ω := by
  simp only [latticeShift_eq_shift]
  exact Shape.shift_shift a b ω

theorem latticeShift_zero (ω : Config) : latticeShift 0 ω = ω := by
  rw [latticeShift_eq_shift]
  exact Shape.shift_zero ω

/-- Under translation invariance, the shifts `Shape.shift z` preserve `P`. -/
theorem IsTranslationInvariant.measurePreserving_shift {P : Measure Config}
    (h : IsTranslationInvariant P) (z : ℤ × ℤ) : MeasurePreserving (Shape.shift z) P P := by
  have hz := h z
  rwa [latticeShift_eq_shift] at hz

end AhlbergHoffman.A2
