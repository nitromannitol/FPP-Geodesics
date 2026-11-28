/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Column

/-!
# Helpers for the polygon integral of affine functions on `∂Q_N`

Support for `sum_perimeter_affine_eq`: the cyclic edge list of a four-block closed polygon, and the
arithmetic series for the sum of an affine function of the index.
-/

public section

namespace AhlbergHoffman.A2.Faces

/-- The arithmetic series: the sum of `α + β j` over `j < n`. -/
theorem perimeterAffine_sum_range_linear (g : ℕ → ℝ) (α β : ℝ) (h : ∀ j : ℕ, g j = α + β * j) (n : ℕ) :
    ((List.range n).map g).sum = n * α + β * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil, h]
    simp only [List.sum_cons, List.sum_nil, Nat.cast_succ]
    ring

/-- The cyclic edge list of a closed polygon made of four blocks of `n + 1` sites each: the edges of the
block `fA` come first, and the last vertex of each block is the first vertex of the next. -/
theorem perimeterAffine_zip_rotate (fA fB fC fD : ℕ → ℤ × ℤ) (n : ℕ)
    (hAB : fA (n + 1) = fB 0) (hBC : fB (n + 1) = fC 0) (hCD : fC (n + 1) = fD 0)
    (hDA : fD (n + 1) = fA 0) :
    (((List.range (n + 1)).map fA ++ (List.range (n + 1)).map fB ++ (List.range (n + 1)).map fC ++
          (List.range (n + 1)).map fD).zip
        (((List.range (n + 1)).map fA ++ (List.range (n + 1)).map fB ++ (List.range (n + 1)).map fC ++
          (List.range (n + 1)).map fD).rotate 1)) =
      (List.range (n + 1)).map (fun j => (fA j, fA (j + 1))) ++
        (List.range (n + 1)).map (fun j => (fB j, fB (j + 1))) ++
        (List.range (n + 1)).map (fun j => (fC j, fC (j + 1))) ++
        (List.range (n + 1)).map (fun j => (fD j, fD (j + 1))) := by
  have hr : ∀ f : ℕ → ℤ × ℤ, (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
    intro f
    rw [List.range_succ_eq_map]
    simp [Function.comp_def]
  have hr' : ∀ f : ℕ → ℤ × ℤ,
      (List.range (n + 1)).map (fun j => f (j + 1)) = (List.range n).map (fun j => f (j + 1)) ++ [f (n + 1)] := by
    intro f
    rw [List.range_succ, List.map_append]
    simp
  have hrot : ((List.range (n + 1)).map fA ++ (List.range (n + 1)).map fB ++ (List.range (n + 1)).map fC ++
          (List.range (n + 1)).map fD).rotate 1 =
      (List.range (n + 1)).map (fun j => fA (j + 1)) ++ (List.range (n + 1)).map (fun j => fB (j + 1)) ++
        (List.range (n + 1)).map (fun j => fC (j + 1)) ++ (List.range (n + 1)).map (fun j => fD (j + 1)) := by
    rw [hr' fA, hr' fB, hr' fC, hr' fD, hAB, hBC, hCD, hDA, hr fA, hr fB, hr fC, hr fD]
    simp [List.rotate_cons_succ]
  rw [hrot, List.zip_append, List.zip_append, List.zip_append, List.zip_map', List.zip_map', List.zip_map',
    List.zip_map']
  all_goals simp

/-- The polygon integral of two affine functions on `∂Q_N` (the proof of
`sum_perimeter_affine_eq`): the edge sum over the four sides, each an arithmetic series. -/
theorem perimeterAffine_sum_eq (u v : ℤ × ℤ → ℝ) (cu au bu cv av bv : ℝ)
    (hu : ∀ x : ℤ × ℤ, u x = cu + au * x.1 + bu * x.2) (hv : ∀ x : ℤ × ℤ, v x = cv + av * x.1 + bv * x.2)
    (N : ℕ) :
    (((squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1)).map fun p =>
        u p.1 * (v p.2 - v p.1) + (u p.2 - u p.1) * (v p.2 - v p.1) / 2).sum =
      (N : ℝ) ^ 2 * (au * bv - bu * av) := by
  cases N with
  | zero => simp
  | succ n =>
    unfold squarePerimeter
    rw [perimeterAffine_zip_rotate _ _ _ _ n (by simp [rotZ]) (by simp [rotZ]) (by simp [rotZ])
      (by simp [rotZ])]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [perimeterAffine_sum_range_linear _ (av * (cu + au / 2)) (av * au) ?_ (n + 1),
      perimeterAffine_sum_range_linear _ (bv * (cu + au * ((n + 1 : ℕ) : ℝ) + bu / 2)) (bv * bu) ?_ (n + 1),
      perimeterAffine_sum_range_linear _
        (-av * (cu + bu * ((n + 1 : ℕ) : ℝ) + au * ((n + 1 : ℕ) : ℝ) - au / 2)) (av * au) ?_ (n + 1),
      perimeterAffine_sum_range_linear _ (-bv * (cu + bu * ((n + 1 : ℕ) : ℝ) - bu / 2)) (bv * bu) ?_ (n + 1)]
    · push_cast
      ring
    all_goals
      intro j
      simp only [hu, hv, rotZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      ring
