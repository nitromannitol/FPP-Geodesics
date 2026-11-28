/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.SourceDesign
public import AhlbergHoffman.Strict.R415.Integrator.NumericChoices
import Mathlib.Tactic

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access

/-- Uniform bound for the scalar h-images of both road directions when their
rational endpoints are within one of the face endpoints.  This is fixed before the final rational frame. -/
def faceSlabBound {μ : PlaneNorm} (f : FlatFace μ) (Q : ℕ) : ℕ :=
  ⌈10 * ((Q : ℝ) + 1) * (‖f.h‖ + 1) * (‖f.a‖ + ‖f.b‖ + 4) + 20⌉₊

/-- All bounded integral slab assignments, a FINITE family fixed before g. -/
abbrev SlabTable (Q B : ℕ) := TestIndex Q → Fin (2*B+1) × Fin (2*B+1)

/-- A test with prescribed integral slab data; the two labels, cells,
box and window are identical to those of `sourceType`. -/
def slabType (Q B : ℕ) (t : SlabTable Q B) (i : TestIndex Q) : TestType :=
  let c : ℤ × ℤ := (testInt Q (i.1 0), testInt Q (i.1 1))
  let d : ℤ × ℤ := (testInt Q (i.1 2), testInt Q (i.1 3))
  { incoming := ⟨i.2 0, (if i.2 0 = 0 then c.2 else c.1) + (i.2 2 : ℕ)⟩
    outgoing := ⟨i.2 1, (if i.2 1 = 0 then d.2 else d.1) + (i.2 3 : ℕ)⟩
    inCell := c, outCell := d, window := 2, box := 4*Q+100
    slabLow := (t i).1.val - (B : ℤ)
    slabHigh := (t i).2.val - (B : ℤ) }

/-- The finite slab variants of the actual `sourceDesign`, with EVERY non-slab
field unchanged. Taking the maximum of their objective budgets makes κ
independent of the later frame g. -/
def slabDesign (p : ℝ) (H m B : ℕ)
    (t : SlabTable (10000*(candidateRadius H m+1)) B) : AccessDesign :=
  let R := candidateRadius H m
  let Q := 10000*(R+1)
  { τ := Fintype.card (TestIndex Q)
    type := fun j => slabType Q B t ((Fintype.equivFin (TestIndex Q)).symm j)
    labelRadius := 4, window := cutWindow H, mult := 100
    supportRadius := 100*(8*H+20+4+cutWindow H+1)
    margin := 100*(8*H+21), candidates := ⟨max 4 m, by omega⟩
    markRadius := R
    separation := 4*(RealizedAccess.envelopeRadius
      { τ := 0, type := Fin.elim0, labelRadius := 4, window := cutWindow H,
        mult := 100, supportRadius := 100*(8*H+20+4+cutWindow H+1), margin := 100*(8*H+21),
        candidates := ⟨max 4 m, by omega⟩, markRadius := 0, separation := 0,
        localRadius := 0, gaugeExponent := 0 } H + 100*(8*H+20+4+cutWindow H+1) + 1)
    localRadius := 100*Q, gaugeExponent := gaugeExponent p }

/-- Matrix arc containing arbitrarily small outward tilts of the limiting
face matrix in the (A,B) frame. It is fixed before g; the selected member
may be chosen after e and g. -/
def tiltedMatrix (s t : ℝ) : P4.PlaneMatrix :=
  !![1, -(min (1/10) (max 0 s) + t); -(min (1/10) (max 0 s) + t), 1]

/-- A fixed compact arc including the limiting matrix at t=0. -/
def tiltedMatrixArc (s : ℝ) : Set P4.PlaneMatrix :=
  tiltedMatrix s '' Set.Icc 0 (1/10)

/-- Thin-geometry data with a fixed positive cone and fixed compact matrix arc.
No road frame occurs in this definition. -/
def uniformThinGeometry (s : ℝ) : P4.ThinGeometryData where
  cone := ProperCone.positive ℝ P4.Plane
  quadrant := fun _ h _ => h _
  directions := !![2, 1; 1, 2]
  interior_column := by
    intro j
    let V : Set P4.Plane := {x | ∀ i, 0 < x i}
    have hV : IsOpen V := by
      simpa only [V, Set.ofPred_forall] using
        (isOpen_iInter_of_finite fun i : Fin 2 =>
          isOpen_lt (continuous_const : Continuous (fun _ : P4.Plane => (0 : ℝ)))
            (continuous_apply i))
    have hsub : V ⊆ (ProperCone.positive ℝ P4.Plane : Set P4.Plane) :=
      fun _ h i => (h i).le
    apply interior_mono hsub
    rw [hV.interior_eq]
    intro i
    fin_cases i <;> fin_cases j <;> norm_num
  directions_det_pos := by norm_num [Matrix.det_fin_two]
  matrices := tiltedMatrixArc s
  compact_matrices := isCompact_Icc.image (by
    unfold tiltedMatrix
    fun_prop)
  matrix_det_pos := by
    rintro E ⟨t, ht, rfl⟩
    have hs0 : 0 ≤ min (1/10 : ℝ) (max 0 s) := le_min (by norm_num) (le_max_left _ _)
    have hs1 : min (1/10 : ℝ) (max 0 s) ≤ 1/10 := min_le_left _ _
    simp only [tiltedMatrix, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [ht.1, ht.2]

end AhlbergHoffman.Strict.R415.Closure
