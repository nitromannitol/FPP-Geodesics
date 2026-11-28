/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Bridge.Shift

/-!
# Period shifts of the staircase and of its internal passage times

Auxiliary lemmas for the sublinear excess (7.2) (`ae_passageTimeIn_stair_excess_le`): translating by a multiple
`i Q = (4 a i, 4 b i)` of the period shifts the vertex index by `i (4a + 4b)` and preserves both closed sides, so the
internal passage times of the shifted configuration `Shape.shift (i Q) ω` are the internal passage times of `ω`
between the shifted vertices.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairExcessSublinearAux

/-- Translating the index of a staircase vertex by `i (4a + 4b)` translates the vertex by `i Q`. -/
theorem stairVertex_add_mul (a : ℕ+) (b : ℕ) (s i : ℤ) :
    stairVertex a b (s + i * (4 * a + 4 * b)) =
      ((stairVertex a b s).1 + i * (4 * a), (stairVertex a b s).2 + i * (4 * b)) := by
  have hN : (4 * (a : ℤ) + 4 * b) ≠ 0 := by have := a.pos; omega
  have hdiv : (s + i * (4 * a + 4 * b)) / (4 * a + 4 * b) = s / (4 * a + 4 * b) + i := by
    rw [Int.add_mul_ediv_right _ _ hN]
  have hmod : (s + i * (4 * a + 4 * b)) % (4 * a + 4 * b) = s % (4 * a + 4 * b) := by
    rw [Int.add_mul_emod_self_right]
  simp only [stairVertex, hdiv, hmod]
  split_ifs <;> simp only [Prod.mk.injEq] <;> constructor <;> ring

/-- Translating a column by `4a i` translates the lowest height of the staircase by `4b i`. -/
theorem stairMin_add_mul (a : ℕ+) (b : ℕ) (x i : ℤ) :
    stairMin a b (x + i * (4 * a)) = stairMin a b x + i * (4 * b) := by
  have hN : (4 * (a : ℤ)) ≠ 0 := by have := a.pos; omega
  have hdiv : (x + i * (4 * a)) / (4 * a) = x / (4 * a) + i := by
    rw [Int.add_mul_ediv_right _ _ hN]
  have hmod : (x + i * (4 * a)) % (4 * a) = x % (4 * a) := by
    rw [Int.add_mul_emod_self_right]
  simp only [stairMin, hdiv, hmod]
  ring

/-- Translating a column by `4a i` translates the highest height of the staircase by `4b i`. -/
theorem stairMax_add_mul (a : ℕ+) (b : ℕ) (x i : ℤ) :
    stairMax a b (x + i * (4 * a)) = stairMax a b x + i * (4 * b) := by
  have hN : (4 * (a : ℤ)) ≠ 0 := by have := a.pos; omega
  have hdiv : (x + i * (4 * a)) / (4 * a) = x / (4 * a) + i := by
    rw [Int.add_mul_ediv_right _ _ hN]
  have hmod : (x + i * (4 * a)) % (4 * a) = x % (4 * a) := by
    rw [Int.add_mul_emod_self_right]
  simp only [stairMax, hdiv, hmod]
  ring

/-- Both closed sides of the staircase are invariant under translation by a multiple `i Q` of the period. -/
theorem add_mem_stairSide_iff (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (z : ℤ × ℤ) (i : ℤ) :
    (z.1 + i * (4 * a), z.2 + i * (4 * b)) ∈ H ↔ z ∈ H := by
  rcases hH with rfl | rfl
  · simp only [stairUpper, Set.mem_ofPred_eq, stairMin_add_mul]
    omega
  · simp only [stairLower, Set.mem_ofPred_eq, stairMax_add_mul]
    omega

/-- The internal passage time in a set `V` of the shifted configuration is the internal passage time of `ω`
between the shifted points, when `V` is invariant under the shift. -/
theorem passageTimeIn_shift (ω : Config) (y : ℤ × ℤ) (V : Set (ℤ × ℤ)) (hV : ∀ z, z + y ∈ V ↔ z ∈ V)
    (u v : ℤ × ℤ) :
    passageTimeIn (Shape.shift y ω) V u v = passageTimeIn ω V (u + y) (v + y) := by
  unfold passageTimeIn
  let e := Bridge.walkEquivOfIso (Bridge.shiftIso y) u v
  have key : ∀ p : grid.Walk u v,
      (⨅ (_ : ∀ z ∈ p.support, z ∈ V), (walkCost (Shape.shift y ω) p : ℝ≥0∞)) =
        (fun q : grid.Walk (u + y) (v + y) => ⨅ (_ : ∀ z ∈ q.support, z ∈ V), (walkCost ω q : ℝ≥0∞)) (e p) := by
    intro p
    have hcost : walkCost (Shape.shift y ω) p = walkCost ω (e p) := by
      rw [Shape.shift_apply]
      exact Bridge.walkCost_comp_edgeShift ω y p
    have hsupp : (∀ z ∈ p.support, z ∈ V) ↔ ∀ z ∈ (e p).support, z ∈ V := by
      rw [show (e p).support = p.support.map (Bridge.shiftIso y) from Bridge.support_walkEquivOfIso _ p]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun z _ => (hV z).symm
    show _ = ⨅ (_ : ∀ z ∈ (e p).support, z ∈ V), (walkCost ω (e p) : ℝ≥0∞)
    rw [hcost]
    exact iInf_congr_Prop hsupp (fun _ => rfl)
  exact (iInf_congr key).trans
    (e.iInf_comp (g := fun q : grid.Walk (u + y) (v + y) => ⨅ (_ : ∀ z ∈ q.support, z ∈ V), (walkCost ω q : ℝ≥0∞)))

/-- Shifting the configuration by `i Q` shifts the staircase indices of the internal passage times by
`i (4a + 4b)`. -/
theorem passageTimeIn_stair_shift (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (i s t : ℤ) :
    passageTimeIn (Shape.shift (i * (4 * a), i * (4 * b)) ω) H (stairVertex a b s) (stairVertex a b t) =
      passageTimeIn ω H (stairVertex a b (s + i * (4 * a + 4 * b))) (stairVertex a b (t + i * (4 * a + 4 * b))) := by
  rw [passageTimeIn_shift ω _ H (fun z => add_mem_stairSide_iff a b hH z i), stairVertex_add_mul,
    stairVertex_add_mul]
  rfl

end AhlbergHoffman.Ordinary.StairExcessSublinearAux
