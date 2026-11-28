/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Square
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Statements.ToPlane

/-! # The lattice exterior of a box is connected -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman AhlbergHoffman.Planar

/-- One step of a walk through the lattice points outside the open box `InBox r`. -/
def coalesceExtStep (r : ℤ) (p q : ℤ × ℤ) : Prop :=
  squareLattice.Adj p q ∧ ¬ InBox r p ∧ ¬ InBox r q

theorem coalesceExtStep_symm (r : ℤ) : Std.Symm (coalesceExtStep r) where
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem coalesceExt_rtg_symm (r : ℤ) {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (coalesceExtStep r) z w) :
    Relation.ReflTransGen (coalesceExtStep r) w z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head ((coalesceExtStep_symm r).symm _ _ hs) ih

/-- Vertical moves in a column outside the box. -/
theorem coalesceExt_col_slide (r : ℤ) {a : ℤ} (ha : ¬ (-r < a ∧ a < r)) (b : ℤ) :
    ∀ n : ℕ, Relation.ReflTransGen (coalesceExtStep r) (a, b) (a, b + n) := by
  intro n
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ⟨?_, ?_, ?_⟩
    · rw [squareLattice_adj_iff]; right; left; exact ⟨rfl, by push_cast; ring⟩
    · intro h; exact ha ⟨h.1, h.2.1⟩
    · intro h; exact ha ⟨h.1, h.2.1⟩

theorem coalesceExt_col_slide' (r : ℤ) {a : ℤ} (ha : ¬ (-r < a ∧ a < r)) (b b' : ℤ) :
    Relation.ReflTransGen (coalesceExtStep r) (a, b) (a, b') := by
  rcases le_total b b' with h | h
  · have := coalesceExt_col_slide r ha b (b' - b).toNat
    rwa [show b + ((b' - b).toNat : ℤ) = b' by omega] at this
  · have := coalesceExt_col_slide r ha b' (b - b').toNat
    rw [show b' + ((b - b').toNat : ℤ) = b by omega] at this
    exact coalesceExt_rtg_symm r this

/-- Horizontal moves in a row outside the box. -/
theorem coalesceExt_row_slide' (r : ℤ) {b : ℤ} (hb : ¬ (-r < b ∧ b < r)) (a a' : ℤ) :
    Relation.ReflTransGen (coalesceExtStep r) (a, b) (a', b) := by
  have key : ∀ (a : ℤ) (n : ℕ),
      Relation.ReflTransGen (coalesceExtStep r) (a, b) (a + n, b) := by
    intro a n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ⟨?_, ?_, ?_⟩
      · rw [squareLattice_adj_iff]; left; exact ⟨by push_cast; ring, rfl⟩
      · intro h; exact hb ⟨h.2.2.1, h.2.2.2⟩
      · intro h; exact hb ⟨h.2.2.1, h.2.2.2⟩
  rcases le_total a a' with h | h
  · have := key a (a' - a).toNat
    rwa [show a + ((a' - a).toNat : ℤ) = a' by omega] at this
  · have := key a' (a - a').toNat
    rw [show a' + ((a - a').toNat : ℤ) = a by omega] at this
    exact coalesceExt_rtg_symm r this

/-- Every lattice point outside the box is joined, outside the box, to the corner `(r, r)`. -/
theorem coalesceExt_reach_corner {r : ℤ} {z : ℤ × ℤ} (hz : ¬ InBox r z) :
    Relation.ReflTransGen (coalesceExtStep r) z (r, r) := by
  obtain ⟨a, b⟩ := z
  by_cases ha : -r < a ∧ a < r
  · have hb : ¬ (-r < b ∧ b < r) := fun h => hz ⟨ha.1, ha.2, h.1, h.2⟩
    exact (coalesceExt_row_slide' r hb a r).trans
      (coalesceExt_col_slide' r (by omega) b r)
  · exact (coalesceExt_col_slide' r ha b r).trans
      (coalesceExt_row_slide' r (by omega) a r)

theorem coalesceExt_reach {r : ℤ} {z w : ℤ × ℤ} (hz : ¬ InBox r z)
    (hw : ¬ InBox r w) : Relation.ReflTransGen (coalesceExtStep r) z w :=
  (coalesceExt_reach_corner hz).trans
    (coalesceExt_rtg_symm r (coalesceExt_reach_corner hw))

theorem coalesce_inBox_mono {r r' : ℤ} (h : r ≤ r') {z : ℤ × ℤ} (hz : InBox r z) : InBox r' z :=
  ⟨by have := hz.1; omega, by have := hz.2.1; omega, by have := hz.2.2.1; omega,
    by have := hz.2.2.2; omega⟩

theorem coalesce_norm_toPlane_le (z : ℤ × ℤ) : ‖toPlane z‖ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [toPlane, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]

theorem coalesce_not_inBox_of_norm {r : ℤ} {z : ℤ × ℤ} (hz : 2 * (r : ℝ) ≤ ‖toPlane z‖) :
    ¬ InBox r z := by
  rintro ⟨h1, h2, h3, h4⟩
  have h := coalesce_norm_toPlane_le z
  have e1 : |(z.1 : ℝ)| < r := by
    have : |z.1| < r := abs_lt.mpr ⟨h1, h2⟩
    exact_mod_cast this
  have e2 : |(z.2 : ℝ)| < r := by
    have : |z.2| < r := abs_lt.mpr ⟨h3, h4⟩
    exact_mod_cast this
  linarith

theorem coalesce_finite_inBox (r : ℤ) : {z : ℤ × ℤ | InBox r z}.Finite := by
  refine ((Set.finite_Icc (-r) r).prod (Set.finite_Icc (-r) r)).subset ?_
  intro z hz
  exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩

/-- A finite stretch of a sequence lies in a common box of positive radius. -/
theorem coalesce_exists_box (f : ℕ → ℤ × ℤ) (M : ℕ) :
    ∃ r : ℤ, 0 < r ∧ ∀ k ≤ M, InBox r (f k) := by
  refine ⟨1 + ∑ k ∈ Finset.range (M + 1), (|(f k).1| + |(f k).2|), ?_, ?_⟩
  · have : 0 ≤ ∑ k ∈ Finset.range (M + 1), (|(f k).1| + |(f k).2|) :=
      Finset.sum_nonneg (fun k _ => by positivity)
    omega
  · intro k hk
    have hle : |(f k).1| + |(f k).2| ≤ ∑ k ∈ Finset.range (M + 1), (|(f k).1| + |(f k).2|) :=
      Finset.single_le_sum (f := fun k => |(f k).1| + |(f k).2|) (fun k _ => by positivity)
        (Finset.mem_range.2 (by omega))
    have h1 := abs_lt.mp (show |(f k).1| < 1 + ∑ k ∈ Finset.range (M + 1),
      (|(f k).1| + |(f k).2|) by linarith [abs_nonneg (f k).2])
    have h2 := abs_lt.mp (show |(f k).2| < 1 + ∑ k ∈ Finset.range (M + 1),
      (|(f k).1| + |(f k).2|) by linarith [abs_nonneg (f k).1])
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end AhlbergHoffman.A2.PartC
