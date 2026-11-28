/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Faces, offset scores, strict colors and the area of three-color offsets

Part II, Section 5.1.
For three potentials `φa, φb, φd` (Busemann functions `B_i(0, ·)` of three ends in counterclockwise
order) and offsets `(s, t) ∈ ℝ²`, every vertex takes the color of the largest of the scores
`φa, φb - s, φd + t` (`eq:colors`). `H_F(a, b, d)` is the Lebesgue area of the offsets for which the
unit face `F` has vertices of all three strict colors.

* `axisFace a c = [c, c + a, c + a + Rot a, c + Rot a]`: the unit face with corner `c` in the signed axes
  `a, Rot a`, listed counterclockwise; `unitFace c = axisFace (1, 0) c`.
* `offsetScores φa φb φd s t : Fin 3 → ℤ² → ℝ`: the three scores of `eq:colors`.
* `IsStrictColor S i w`: score `i` is the strict maximum at `w`.
* `HasThreeStrictColors S W`: the vertex list `W` has a strict winner of each of the three colors.
* `faceArea φa φb φd W = H_F(a, b, d)` for the face listed by `W`.
* `signedTransitions col i j W`: along the closed list `W`, the number of `i → j` transitions minus the
  number of `j → i` transitions (the bond values `I_ij` summed over the closed walk).
-/

open MeasureTheory

@[expose] public section

namespace AhlbergHoffman.A2

/-- The unit lattice face with corner `c` in the signed axes `a`, `Rot a`, listed counterclockwise
when `a` is a signed coordinate unit vector. -/
def axisFace (a c : ℤ × ℤ) : List (ℤ × ℤ) :=
  [c, c + a, c + a + rotZ a, c + rotZ a]

/-- The unit lattice face `c + [0, 1]²`, listed counterclockwise from its lower-left corner `c`. -/
def unitFace (c : ℤ × ℤ) : List (ℤ × ℤ) :=
  axisFace (1, 0) c

/-- The three offset scores `φa`, `φb - s`, `φd + t` of `eq:colors` (Part II, (5.1)). -/
def offsetScores (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) : Fin 3 → ℤ × ℤ → ℝ :=
  ![φa, fun w => φb w - s, fun w => φd w + t]

/-- Color `i` is the strict winner at `w`: its score is strictly larger than the two others. -/
def IsStrictColor (S : Fin 3 → ℤ × ℤ → ℝ) (i : Fin 3) (w : ℤ × ℤ) : Prop :=
  ∀ j : Fin 3, j ≠ i → S j w < S i w

/-- The vertices listed by `W` include a strict winner of each of the three colors. -/
def HasThreeStrictColors (S : Fin 3 → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) : Prop :=
  ∀ i : Fin 3, ∃ w ∈ W, IsStrictColor S i w

/-- `H_F(a, b, d)` (Part II, Section 5.1):
the Lebesgue area of the offsets `(s, t)` for which the face listed by `W` has vertices of all three
strict colors. -/
noncomputable def faceArea (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) : ENNReal :=
  volume {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W}

/-- Along the closed vertex list `W` (closing step from the last entry to the first), the number of
transitions from color `i` to color `j` minus the number from `j` to `i` (Part II, Section 5.1). -/
def signedTransitions (col : ℤ × ℤ → Fin 3) (i j : Fin 3) (W : List (ℤ × ℤ)) : ℤ :=
  ((W.zip (W.rotate 1)).map fun p =>
    ((if col p.1 = i ∧ col p.2 = j then 1 else 0) - (if col p.1 = j ∧ col p.2 = i then 1 else 0) : ℤ)).sum

/-- Membership in the unit face with corner `c` in the axes `a`, `Rot a`. -/
theorem mem_axisFace {a c w : ℤ × ℤ} :
    w ∈ axisFace a c ↔ w = c ∨ w = c + a ∨ w = c + a + rotZ a ∨ w = c + rotZ a := by
  simp [axisFace]

/-- A face has four vertices. -/
@[simp] theorem axisFace_length (a c : ℤ × ℤ) : (axisFace a c).length = 4 :=
  rfl

/-- The corner is a vertex of its face. -/
theorem self_mem_axisFace (a c : ℤ × ℤ) : c ∈ axisFace a c := by
  simp [axisFace]

/-- A face has four vertices. -/
@[simp] theorem unitFace_length (c : ℤ × ℤ) : (unitFace c).length = 4 :=
  rfl

/-- The vertices of the unit face `c + [0, 1]²`, listed counterclockwise from `c`. -/
theorem unitFace_eq (c : ℤ × ℤ) : unitFace c = [c, c + (1, 0), c + (1, 1), c + (0, 1)] := by
  simp only [unitFace, axisFace, rotZ, neg_zero, List.cons.injEq, and_true, true_and]
  ext <;> simp

/-- Membership in the unit face `c + [0, 1]²`. -/
theorem mem_unitFace {c w : ℤ × ℤ} :
    w ∈ unitFace c ↔ w = c ∨ w = c + (1, 0) ∨ w = c + (1, 1) ∨ w = c + (0, 1) := by
  rw [unitFace_eq]
  simp

/-- The corner is a vertex of its unit face. -/
theorem self_mem_unitFace (c : ℤ × ℤ) : c ∈ unitFace c :=
  self_mem_axisFace _ _

/-- The first score is `φa`. -/
@[simp] theorem offsetScores_zero (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) :
    offsetScores φa φb φd s t 0 = φa :=
  rfl

/-- The second score is `φb - s`. -/
@[simp] theorem offsetScores_one (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) :
    offsetScores φa φb φd s t 1 = fun w => φb w - s :=
  rfl

/-- The third score is `φd + t`. -/
@[simp] theorem offsetScores_two (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) :
    offsetScores φa φb φd s t 2 = fun w => φd w + t :=
  rfl

/-- The first score at `w`. -/
theorem offsetScores_zero_apply (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) (w : ℤ × ℤ) :
    offsetScores φa φb φd s t 0 w = φa w :=
  rfl

/-- The second score at `w`. -/
theorem offsetScores_one_apply (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) (w : ℤ × ℤ) :
    offsetScores φa φb φd s t 1 w = φb w - s :=
  rfl

/-- The third score at `w`. -/
theorem offsetScores_two_apply (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) (w : ℤ × ℤ) :
    offsetScores φa φb φd s t 2 w = φd w + t :=
  rfl

/-- At the zero offset the scores are the three potentials. -/
theorem offsetScores_zero_offset (φa φb φd : ℤ × ℤ → ℝ) :
    offsetScores φa φb φd 0 0 = ![φa, φb, φd] := by
  simp [offsetScores]

/-- At most one color is the strict winner at a vertex. -/
theorem IsStrictColor.eq {S : Fin 3 → ℤ × ℤ → ℝ} {i j : Fin 3} {w : ℤ × ℤ}
    (hi : IsStrictColor S i w) (hj : IsStrictColor S j w) : i = j := by
  by_contra hij
  exact lt_asymm (hi j (Ne.symm hij)) (hj i hij)

/-- A vertex list with strict winners of all three colors is not empty. -/
theorem HasThreeStrictColors.ne_nil {S : Fin 3 → ℤ × ℤ → ℝ} {W : List (ℤ × ℤ)}
    (h : HasThreeStrictColors S W) : W ≠ [] := by
  rintro rfl
  obtain ⟨w, hw, -⟩ := h 0
  simp at hw

/-- Enlarging the vertex list preserves the three strict colors. -/
theorem HasThreeStrictColors.mono {S : Fin 3 → ℤ × ℤ → ℝ} {W W' : List (ℤ × ℤ)}
    (h : HasThreeStrictColors S W) (hW : W ⊆ W') : HasThreeStrictColors S W' := fun i => by
  obtain ⟨w, hw, hi⟩ := h i
  exact ⟨w, hW hw, hi⟩

/-- The empty vertex list has area zero. -/
@[simp] theorem faceArea_nil (φa φb φd : ℤ × ℤ → ℝ) : faceArea φa φb φd [] = 0 := by
  have : {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) []} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => h.ne_nil rfl
  simp [faceArea, this]

/-- The face area is monotone in the vertex list. -/
theorem faceArea_mono (φa φb φd : ℤ × ℤ → ℝ) {W W' : List (ℤ × ℤ)} (hW : W ⊆ W') :
    faceArea φa φb φd W ≤ faceArea φa φb φd W' :=
  measure_mono fun _ hp => HasThreeStrictColors.mono hp hW

/-- The empty closed list has no transitions. -/
@[simp] theorem signedTransitions_nil (col : ℤ × ℤ → Fin 3) (i j : Fin 3) :
    signedTransitions col i j [] = 0 := by
  simp [signedTransitions]

/-- A closed list of one vertex has no transitions. -/
@[simp] theorem signedTransitions_singleton (col : ℤ × ℤ → Fin 3) (i j : Fin 3) (w : ℤ × ℤ) :
    signedTransitions col i j [w] = 0 := by
  simp only [signedTransitions, List.rotate_singleton, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases h : col w = i ∧ col w = j <;> simp [h, and_comm]

/-- Transitions from a color to itself cancel. -/
@[simp] theorem signedTransitions_self (col : ℤ × ℤ → Fin 3) (i : Fin 3) (W : List (ℤ × ℤ)) :
    signedTransitions col i i W = 0 := by
  simp [signedTransitions]

/-- The signed count is antisymmetric in the two colors. -/
theorem signedTransitions_swap (col : ℤ × ℤ → Fin 3) (i j : Fin 3) (W : List (ℤ × ℤ)) :
    signedTransitions col j i W = - signedTransitions col i j W := by
  unfold signedTransitions
  rw [List.sum_neg, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp

end AhlbergHoffman.A2
