/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# Telescoping of box averages of a cocycle (helper H9)

Row and column telescoping of an additive cocycle over `U + K_N`.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.A2.PartD

private theorem meansTele_sum_Icc (h : ℤ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (h (i + 1) - h i) = h (N + 1) - h (-(N : ℤ)) := by
  have key : ∀ n : ℤ, -(N : ℤ) ≤ n → ∑ i ∈ Finset.Ico (-(N : ℤ)) n, (h (i + 1) - h i) = h n - h (-(N : ℤ)) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      have hI : Finset.Ico (-(N : ℤ)) (n + 1) = insert n (Finset.Ico (-(N : ℤ)) n) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]; ring
  have := key (N + 1) (by omega)
  have e : Finset.Icc (-(N : ℤ)) N = Finset.Ico (-(N : ℤ)) (N + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e, this]

private theorem meansTele_toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i; fin_cases i <;> simp [toPlane]

private theorem meansTele_abs_boundary {D : ℝ} {f : ℤ × ℤ → ℝ} {S : Finset (ℤ × ℤ)}
    (hf : ∀ z ∈ S, |f z| ≤ D) {x y : ℤ × ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ 2 * D := by
  have h1 := hf x hx
  have h2 := hf y hy
  rw [abs_le] at *; constructor <;> linarith

theorem abs_boxAverage_cocycle_sub_le {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsCocycle B)
    (a b : Plane →L[ℝ] ℝ) (t : ℝ) {N : ℕ} (hN : 1 ≤ N) {U : ℤ × ℤ} (hU : U ∈ boxFinset N)
    {e : ℤ × ℤ} (he : e = (1, 0) ∨ e = (0, 1)) :
    |(∑ w ∈ boxFinset N, B (U + w) (U + w + e)) / ((boxFinset N).card : ℝ) - a (toPlane e) -
        t * (b - a) (toPlane e)| ≤
      (⨆ z : (boxFinset (3 * N) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - t * (b - a) (toPlane z)|) / (N : ℝ) := by
  set f : ℤ × ℤ → ℝ := fun z => B 0 z - a (toPlane z) - t * (b - a) (toPlane z) with hfdef
  set D : ℝ := ⨆ z : (boxFinset (3 * N) : Set (ℤ × ℤ)), |f z| with hD
  have hbdd : BddAbove (Set.range fun z : (boxFinset (3 * N) : Set (ℤ × ℤ)) => |f z|) :=
    (Set.finite_range _).bddAbove
  have hfD : ∀ z ∈ boxFinset (3 * N), |f z| ≤ D := fun z hz =>
    le_ciSup hbdd (⟨z, hz⟩ : (boxFinset (3 * N) : Set (ℤ × ℤ)))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ D := (abs_nonneg _).trans (hfD 0 (by
    simp only [mem_boxFinset]; simp))
  have hcard : ((boxFinset N).card : ℝ) = (2 * N + 1) ^ 2 := by
    rw [card_boxFinset]; push_cast; ring
  -- pointwise identity
  have hterm : ∀ w : ℤ × ℤ, B (U + w) (U + w + e) - a (toPlane e) - t * (b - a) (toPlane e) =
      f (U + w + e) - f (U + w) := by
    intro w
    have hc := hB 0 (U + w) (U + w + e)
    simp only [hfdef, meansTele_toPlane_add, map_add]
    linarith
  have hsum : (∑ w ∈ boxFinset N, B (U + w) (U + w + e)) / ((boxFinset N).card : ℝ) - a (toPlane e) -
      t * (b - a) (toPlane e) =
      (∑ w ∈ boxFinset N, (f (U + w + e) - f (U + w))) / ((boxFinset N).card : ℝ) := by
    have hc : ((boxFinset N).card : ℝ) ≠ 0 := by rw [hcard]; positivity
    have : ∑ w ∈ boxFinset N, (f (U + w + e) - f (U + w)) =
        ∑ w ∈ boxFinset N, (B (U + w) (U + w + e) - a (toPlane e) - t * (b - a) (toPlane e)) :=
      Finset.sum_congr rfl fun w _ => (hterm w).symm
    rw [this, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hsum]
  -- membership of the endpoints
  have hUb := mem_boxFinset.1 hU
  rw [abs_le, abs_le] at hUb
  -- the telescoped sum
  have hbound : |∑ w ∈ boxFinset N, (f (U + w + e) - f (U + w))| ≤ 2 * D * (2 * N + 1) := by
    unfold boxFinset
    rw [Finset.sum_product]
    rcases he with rfl | rfl
    · rw [Finset.sum_comm]
      have : ∀ j ∈ Finset.Icc (-(N : ℤ)) N,
          ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (f (U + (i, j) + (1, 0)) - f (U + (i, j))) =
            f (U + ((N : ℤ) + 1, j) ) - f (U + (-(N : ℤ), j)) := by
        intro j _
        have := meansTele_sum_Icc (fun i => f (U + (i, j))) N
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : U + (i, j) + (1, 0) = U + (i + 1, j) := by ext <;> simp [add_assoc]
        rw [e]
      rw [Finset.sum_congr rfl this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj : ∀ j ∈ Finset.Icc (-(N : ℤ)) N, |f (U + ((N : ℤ) + 1, j)) - f (U + (-(N : ℤ), j))| ≤ 2 * D := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        refine meansTele_abs_boundary hfD ?_ ?_
        · simp only [mem_boxFinset, Prod.fst_add, Prod.snd_add]
          rw [abs_le, abs_le] at *; push_cast; constructor <;> constructor <;> omega
        · simp only [mem_boxFinset, Prod.fst_add, Prod.snd_add]
          rw [abs_le, abs_le] at *; push_cast; constructor <;> constructor <;> omega
      calc _ ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) N, 2 * D := Finset.sum_le_sum hj
        _ = 2 * D * (2 * N + 1) := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have : (N : ℤ) + 1 - -(N : ℤ) = 2 * N + 1 := by ring
          rw [this]
          rw [show (2 * (N : ℤ) + 1).toNat = 2 * N + 1 by omega]; push_cast; ring
    · have : ∀ i ∈ Finset.Icc (-(N : ℤ)) N,
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (f (U + (i, j) + (0, 1)) - f (U + (i, j))) =
            f (U + (i, (N : ℤ) + 1)) - f (U + (i, -(N : ℤ))) := by
        intro i _
        have := meansTele_sum_Icc (fun j => f (U + (i, j))) N
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : U + (i, j) + (0, 1) = U + (i, j + 1) := by ext <;> simp [add_assoc]
        rw [e]
      rw [Finset.sum_congr rfl this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj : ∀ i ∈ Finset.Icc (-(N : ℤ)) N, |f (U + (i, (N : ℤ) + 1)) - f (U + (i, -(N : ℤ)))| ≤ 2 * D := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        refine meansTele_abs_boundary hfD ?_ ?_
        · simp only [mem_boxFinset, Prod.fst_add, Prod.snd_add]
          rw [abs_le, abs_le] at *; push_cast; constructor <;> constructor <;> omega
        · simp only [mem_boxFinset, Prod.fst_add, Prod.snd_add]
          rw [abs_le, abs_le] at *; push_cast; constructor <;> constructor <;> omega
      calc _ ≤ ∑ _i ∈ Finset.Icc (-(N : ℤ)) N, 2 * D := Finset.sum_le_sum hj
        _ = 2 * D * (2 * N + 1) := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have : (N : ℤ) + 1 - -(N : ℤ) = 2 * N + 1 := by ring
          rw [this]
          rw [show (2 * (N : ℤ) + 1).toNat = 2 * N + 1 by omega]; push_cast; ring
  rw [abs_div, abs_of_pos (by rw [hcard]; positivity : (0 : ℝ) < ((boxFinset N).card : ℝ)), hcard,
    div_le_div_iff₀ (by positivity) hNpos]
  calc |∑ w ∈ boxFinset N, (f (U + w + e) - f (U + w))| * N ≤ 2 * D * (2 * N + 1) * N :=
        mul_le_mul_of_nonneg_right hbound hNpos.le
    _ ≤ D * (2 * N + 1) ^ 2 := by nlinarith [mul_nonneg h0 hNpos.le, mul_nonneg h0 (sq_nonneg (N:ℝ))]

end AhlbergHoffman.A2.PartD
