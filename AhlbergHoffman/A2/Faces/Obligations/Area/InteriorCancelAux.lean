/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterAffineAux

/-!
# Helpers for the cancellation of interior bonds over `Q_N`

Helper for `sum_loopIntegral_axisFace` (Part II, Section 5.2).

For an antisymmetric bond function `e` (`e y x = - e x y`, the bond swap), the sum over the unit faces of `Q_N`
of the closed sum of `e` along the face is the closed sum of `e` along the perimeter of `Q_N`:
the face sum is `H j k + V (j+1) k - H j (k+1) - V j k` for the horizontal and vertical bonds `H`, `V`, the
double sum telescopes to the four boundary sums, and the perimeter list has exactly these bonds.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-- The lattice point `j a + k Rot a` of the square lattice in the axes `a`, `Rot a`. -/
def interiorCancel_pt (a : ℤ × ℤ) (j k : ℤ) : ℤ × ℤ := j • a + k • rotZ a

/-- A list sum over `List.range` is the corresponding finite sum. -/
theorem interiorCancel_list_sum_range (g : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_eq_multiset_sum]
  rfl

/-- The closed sum of an antisymmetric bond function around a unit face: two horizontal and two vertical
bonds, the reversed ones rewritten by antisymmetry. -/
theorem interiorCancel_face_sum (e : ℤ × ℤ → ℤ × ℤ → ℝ) (he : ∀ x y, e y x = -e x y) (a : ℤ × ℤ)
    (j k : ℤ) :
    (((axisFace a (interiorCancel_pt a j k)).zip ((axisFace a (interiorCancel_pt a j k)).rotate 1)).map
        fun p => e p.1 p.2).sum =
      (e (interiorCancel_pt a j k) (interiorCancel_pt a (j + 1) k) -
          e (interiorCancel_pt a j (k + 1)) (interiorCancel_pt a (j + 1) (k + 1))) +
        (e (interiorCancel_pt a (j + 1) k) (interiorCancel_pt a (j + 1) (k + 1)) -
          e (interiorCancel_pt a j k) (interiorCancel_pt a j (k + 1))) := by
  have h1 : interiorCancel_pt a j k + a = interiorCancel_pt a (j + 1) k := by
    unfold interiorCancel_pt
    module
  have h2 : interiorCancel_pt a j k + a + rotZ a = interiorCancel_pt a (j + 1) (k + 1) := by
    unfold interiorCancel_pt
    module
  have h3 : interiorCancel_pt a j k + rotZ a = interiorCancel_pt a j (k + 1) := by
    unfold interiorCancel_pt
    module
  have hrot : ∀ x0 x1 x2 x3 : ℤ × ℤ, [x0, x1, x2, x3].rotate 1 = [x1, x2, x3, x0] := fun _ _ _ _ => rfl
  unfold axisFace
  rw [hrot, h2, h1, h3]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rw [he (interiorCancel_pt a (j + 1) (k + 1)) (interiorCancel_pt a j (k + 1)),
    he (interiorCancel_pt a j (k + 1)) (interiorCancel_pt a j k)]
  ring

/-- The sum over the faces of `Q_N` of the face sums telescopes to the four boundary sums. -/
theorem interiorCancel_double_sum (e : ℤ × ℤ → ℤ × ℤ → ℝ) (he : ∀ x y, e y x = -e x y) (a : ℤ × ℤ)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (((axisFace a (interiorCancel_pt a (j : ℤ) (k : ℤ))).zip
            ((axisFace a (interiorCancel_pt a (j : ℤ) (k : ℤ))).rotate 1)).map fun p => e p.1 p.2).sum =
      (∑ j ∈ Finset.range N, e (interiorCancel_pt a (j : ℤ) 0) (interiorCancel_pt a ((j : ℤ) + 1) 0) +
          ∑ k ∈ Finset.range N, e (interiorCancel_pt a (N : ℤ) (k : ℤ)) (interiorCancel_pt a (N : ℤ) ((k : ℤ) + 1))) -
        (∑ j ∈ Finset.range N, e (interiorCancel_pt a (j : ℤ) (N : ℤ)) (interiorCancel_pt a ((j : ℤ) + 1) (N : ℤ)) +
          ∑ k ∈ Finset.range N, e (interiorCancel_pt a 0 (k : ℤ)) (interiorCancel_pt a 0 ((k : ℤ) + 1))) := by
  simp_rw [interiorCancel_face_sum e he, Finset.sum_add_distrib]
  have hH : ∀ j : ℕ, ∑ k ∈ Finset.range N,
      (e (interiorCancel_pt a (j : ℤ) (k : ℤ)) (interiorCancel_pt a ((j : ℤ) + 1) (k : ℤ)) -
        e (interiorCancel_pt a (j : ℤ) ((k : ℤ) + 1)) (interiorCancel_pt a ((j : ℤ) + 1) ((k : ℤ) + 1))) =
      e (interiorCancel_pt a (j : ℤ) 0) (interiorCancel_pt a ((j : ℤ) + 1) 0) -
        e (interiorCancel_pt a (j : ℤ) (N : ℤ)) (interiorCancel_pt a ((j : ℤ) + 1) (N : ℤ)) := by
    intro j
    have := Finset.sum_range_sub'
      (fun k : ℕ => e (interiorCancel_pt a (j : ℤ) (k : ℤ)) (interiorCancel_pt a ((j : ℤ) + 1) (k : ℤ))) N
    simpa using this
  have hV : ∀ k : ℕ, ∑ j ∈ Finset.range N,
      (e (interiorCancel_pt a ((j : ℤ) + 1) (k : ℤ)) (interiorCancel_pt a ((j : ℤ) + 1) ((k : ℤ) + 1)) -
        e (interiorCancel_pt a (j : ℤ) (k : ℤ)) (interiorCancel_pt a (j : ℤ) ((k : ℤ) + 1))) =
      e (interiorCancel_pt a (N : ℤ) (k : ℤ)) (interiorCancel_pt a (N : ℤ) ((k : ℤ) + 1)) -
        e (interiorCancel_pt a 0 (k : ℤ)) (interiorCancel_pt a 0 ((k : ℤ) + 1)) := by
    intro k
    have := Finset.sum_range_sub
      (fun j : ℕ => e (interiorCancel_pt a (j : ℤ) (k : ℤ)) (interiorCancel_pt a (j : ℤ) ((k : ℤ) + 1))) N
    simpa using this
  simp_rw [hH]
  rw [Finset.sum_comm]
  simp_rw [hV, Finset.sum_sub_distrib]
  ring

/-- The closed sum of a bond function around the perimeter of `Q_N`: the four sides contribute the bonds of
the bottom, right, top and left blocks. -/
theorem interiorCancel_perimeter_sum (e : ℤ × ℤ → ℤ × ℤ → ℝ) (a : ℤ × ℤ) (N : ℕ) :
    (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p => e p.1 p.2).sum =
      ∑ j ∈ Finset.range N, e (interiorCancel_pt a (j : ℤ) 0) (interiorCancel_pt a ((j : ℤ) + 1) 0) +
        ∑ k ∈ Finset.range N, e (interiorCancel_pt a (N : ℤ) (k : ℤ)) (interiorCancel_pt a (N : ℤ) ((k : ℤ) + 1)) +
        ∑ j ∈ Finset.range N, e (interiorCancel_pt a ((N : ℤ) - j) (N : ℤ))
          (interiorCancel_pt a ((N : ℤ) - j - 1) (N : ℤ)) +
        ∑ k ∈ Finset.range N, e (interiorCancel_pt a 0 ((N : ℤ) - k)) (interiorCancel_pt a 0 ((N : ℤ) - k - 1)) := by
  cases N with
  | zero => simp
  | succ n =>
    unfold squarePerimeter
    rw [perimeterAffine_zip_rotate _ _ _ _ n (by simp [rotZ]) (by simp [rotZ]) (by simp [rotZ])
      (by simp [rotZ])]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      interiorCancel_list_sum_range]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [interiorCancel_pt]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        unfold interiorCancel_pt
        push_cast
        ring_nf
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1 <;> (unfold interiorCancel_pt; push_cast; try simp; try ring_nf)

/-- Walking a side backwards from `P N` to `P 0` contributes minus the forward bonds. -/
theorem interiorCancel_reflect_sum (e : ℤ × ℤ → ℤ × ℤ → ℝ) (he : ∀ x y, e y x = -e x y) (P : ℤ → ℤ × ℤ)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, e (P ((N : ℤ) - j)) (P ((N : ℤ) - j - 1)) =
      -∑ j ∈ Finset.range N, e (P (j : ℤ)) (P ((j : ℤ) + 1)) := by
  have hr := Finset.sum_range_reflect (fun j : ℕ => e (P (j : ℤ)) (P ((j : ℤ) + 1))) N
  calc ∑ j ∈ Finset.range N, e (P ((N : ℤ) - j)) (P ((N : ℤ) - j - 1))
      = ∑ j ∈ Finset.range N, -(e (P ((N - 1 - j : ℕ) : ℤ)) (P (((N - 1 - j : ℕ) : ℤ) + 1))) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < N := Finset.mem_range.mp hj
        have h : ((N - 1 - j : ℕ) : ℤ) = (N : ℤ) - j - 1 := by omega
        rw [h, sub_add_cancel]
        exact he (P ((N : ℤ) - j - 1)) (P ((N : ℤ) - j))
    _ = -∑ j ∈ Finset.range N, e (P ((N - 1 - j : ℕ) : ℤ)) (P (((N - 1 - j : ℕ) : ℤ) + 1)) :=
        Finset.sum_neg_distrib _
    _ = -∑ j ∈ Finset.range N, e (P (j : ℤ)) (P ((j : ℤ) + 1)) := by rw [hr]

/-- **Interior bonds cancel**: for an antisymmetric bond function the sum over the unit faces of `Q_N` of the
closed face sums is the closed sum around the perimeter of `Q_N`. -/
theorem interiorCancel_main (e : ℤ × ℤ → ℤ × ℤ → ℝ) (he : ∀ x y, e y x = -e x y) (a : ℤ × ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (((axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)).zip
            ((axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)).rotate 1)).map fun p => e p.1 p.2).sum =
      (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p => e p.1 p.2).sum := by
  have h1 := interiorCancel_double_sum e he a N
  rw [interiorCancel_perimeter_sum,
    interiorCancel_reflect_sum e he (fun t => interiorCancel_pt a t (N : ℤ)) N,
    interiorCancel_reflect_sum e he (fun t => interiorCancel_pt a 0 t) N]
  exact h1.trans (by ring)

end AhlbergHoffman.A2.Faces
