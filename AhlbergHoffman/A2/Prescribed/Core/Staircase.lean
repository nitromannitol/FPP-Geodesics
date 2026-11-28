/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Basic.ENNReal.Basic

/-!
# Periodic staircases, their closed sides and the intrinsic side distance

Part II, Section 3.1. Fix a primitive lattice vector `q ≠ 0` and a coordinate-monotone
path from `x` to `x + q` (its *period word*: a nonempty list of unit steps, all in `{σ₁ e₁, σ₂ e₂}` for
fixed signs, with sum `q`). Repeating it by integer multiples of `q` gives the staircase
`w : ℤ → ℤ²`, `w (n L + i) = x + n q + (first i steps)` (`L` the word length), with `w (n L) = x + n q`.
Its two closed sides are the staircase together with the sites on one side of it (`Planar.IsLeftOf`,
`Planar.IsRightOf`: joined to a left/right neighbour by a walk avoiding the staircase). `D` is the
intrinsic passage distance of a closed side: the infimum of the passage times of walks all of whose
vertices lie in it.

* `IsPeriodWord w`: `w` is the word of a coordinate-monotone path with primitive displacement;
* `staircaseLine x w : ℤ → ℤ²`;
* `closedLeftSide ℓ`, `closedRightSide ℓ`;
* `sideDist ω S a b` (in `ℝ≥0∞`, `⊤` if no walk in `S` joins `a` to `b`).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `w` is the period word of a coordinate-monotone staircase (Part II, Section 3.1):
nonempty, every step is `σ₁ (1, 0)` or `σ₂ (0, 1)` for fixed signs `σ₁, σ₂ ∈ {1, -1}`, and the
displacement `w.sum` is a primitive vector. -/
def IsPeriodWord (w : List (ℤ × ℤ)) : Prop :=
  w ≠ [] ∧ (∃ σ₁ σ₂ : ℤ, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
    ∀ s ∈ w, s = (σ₁, 0) ∨ s = (0, σ₂)) ∧ IsPrimitiveVec w.sum

/-- The staircase through `x` with period word `w`: `n ↦ x + ⌊n / L⌋ q + (sum of the first n mod L
steps)`, `L = w.length`, `q = w.sum`; it visits `x + k q` at `n = k L`. -/
def staircaseLine (x : ℤ × ℤ) (w : List (ℤ × ℤ)) (n : ℤ) : ℤ × ℤ :=
  x + (n / (w.length : ℤ)) • w.sum + (w.take (n % (w.length : ℤ)).toNat).sum

/-- The closed left side of the line `ℓ`: `ℓ` together with the sites to its left. -/
def closedLeftSide (ℓ : ℤ → ℤ × ℤ) : Set (ℤ × ℤ) :=
  Set.range ℓ ∪ {z | Planar.IsLeftOf ℓ z}

/-- The closed right side of the line `ℓ`: `ℓ` together with the sites to its right. -/
def closedRightSide (ℓ : ℤ → ℤ × ℤ) : Set (ℤ × ℤ) :=
  Set.range ℓ ∪ {z | Planar.IsRightOf ℓ z}

/-- The intrinsic passage distance `D(a, b)` of the set `S` (Part II, Section 3.1): the
infimum of `T(π)` over walks `π` from `a` to `b` all of whose vertices lie in `S`; `⊤` if there is
none. -/
noncomputable def sideDist (ω : Config) (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : ENNReal :=
  ⨅ (p : grid.Walk a b) (_ : ∀ v ∈ p.support, v ∈ S), ((walkCost ω p : NNReal) : ENNReal)

/-- A period word is nonempty. -/
theorem IsPeriodWord.ne_nil {w : List (ℤ × ℤ)} (h : IsPeriodWord w) : w ≠ [] :=
  h.1

/-- The displacement of a period word is primitive. -/
theorem IsPeriodWord.isPrimitiveVec {w : List (ℤ × ℤ)} (h : IsPeriodWord w) :
    IsPrimitiveVec w.sum :=
  h.2.2

/-- The staircase through `x` starts at `x`. -/
@[simp] theorem staircaseLine_zero (x : ℤ × ℤ) (w : List (ℤ × ℤ)) : staircaseLine x w 0 = x := by
  simp [staircaseLine]

/-- At multiples `n = k L` of the word length the staircase is at `x + k q`, `q = w.sum`. -/
theorem staircaseLine_mul {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (hw : w ≠ []) (k : ℤ) :
    staircaseLine x w (k * (w.length : ℤ)) = x + k • w.sum := by
  have hL : (w.length : ℤ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.mpr hw).ne'
  simp [staircaseLine, Int.mul_ediv_cancel _ hL]

/-- Going one period further along the staircase adds the displacement `w.sum`. -/
theorem staircaseLine_add_length {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (hw : w ≠ []) (n : ℤ) :
    staircaseLine x w (n + (w.length : ℤ)) = staircaseLine x w n + w.sum := by
  have hL : (w.length : ℤ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.mpr hw).ne'
  simp only [staircaseLine, Int.add_ediv_of_dvd_right (dvd_refl _), Int.add_emod_right,
    Int.ediv_self hL, add_smul, one_smul]
  abel

/-- The staircase is at `x` for the indices multiples of the word length (the form for a period
word). -/
theorem IsPeriodWord.staircaseLine_mul {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (h : IsPeriodWord w) (k : ℤ) :
    staircaseLine x w (k * (w.length : ℤ)) = x + k • w.sum :=
  _root_.AhlbergHoffman.A2.staircaseLine_mul h.ne_nil k

/-- The line lies in its closed left side. -/
theorem range_subset_closedLeftSide (ℓ : ℤ → ℤ × ℤ) : Set.range ℓ ⊆ closedLeftSide ℓ :=
  Set.subset_union_left

/-- The line lies in its closed right side. -/
theorem range_subset_closedRightSide (ℓ : ℤ → ℤ × ℤ) : Set.range ℓ ⊆ closedRightSide ℓ :=
  Set.subset_union_left

/-- Every vertex of the line lies in its closed left side. -/
theorem apply_mem_closedLeftSide (ℓ : ℤ → ℤ × ℤ) (n : ℤ) : ℓ n ∈ closedLeftSide ℓ :=
  range_subset_closedLeftSide ℓ ⟨n, rfl⟩

/-- Every vertex of the line lies in its closed right side. -/
theorem apply_mem_closedRightSide (ℓ : ℤ → ℤ × ℤ) (n : ℤ) : ℓ n ∈ closedRightSide ℓ :=
  range_subset_closedRightSide ℓ ⟨n, rfl⟩

/-- Every walk inside `S` bounds the side distance by its cost. -/
theorem sideDist_le_walkCost (ω : Config) (S : Set (ℤ × ℤ)) {a b : ℤ × ℤ} (p : grid.Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ S) : sideDist ω S a b ≤ ((walkCost ω p : NNReal) : ENNReal) :=
  iInf₂_le (f := fun (p : grid.Walk a b) (_ : ∀ v ∈ p.support, v ∈ S) =>
    ((walkCost ω p : NNReal) : ENNReal)) p hp

/-- If some walk inside `S` joins `a` to `b`, the side distance is finite. -/
theorem sideDist_lt_top (ω : Config) (S : Set (ℤ × ℤ)) {a b : ℤ × ℤ} (p : grid.Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ S) : sideDist ω S a b < ⊤ :=
  (sideDist_le_walkCost ω S p hp).trans_lt ENNReal.coe_lt_top

/-- Enlarging the set decreases the intrinsic distance. -/
theorem sideDist_mono (ω : Config) {S S' : Set (ℤ × ℤ)} (h : S ⊆ S') (a b : ℤ × ℤ) :
    sideDist ω S' a b ≤ sideDist ω S a b :=
  le_iInf₂ fun p hp => sideDist_le_walkCost ω S' p fun v hv => h (hp v hv)

/-- The intrinsic distance of a set is at least the passage time. -/
theorem passageTime_le_sideDist (ω : Config) (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) :
    ((passageTime ω a b : NNReal) : ENNReal) ≤ sideDist ω S a b :=
  le_iInf₂ fun p _ => ENNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) p)

/-- The intrinsic distance from a point of `S` to itself is zero. -/
theorem sideDist_self (ω : Config) {S : Set (ℤ × ℤ)} {a : ℤ × ℤ} (ha : a ∈ S) :
    sideDist ω S a a = 0 := by
  refine le_antisymm ?_ zero_le
  refine (sideDist_le_walkCost ω S (SimpleGraph.Walk.nil : grid.Walk a a) (by simpa using ha)).trans ?_
  simp [walkCost]

/-- The intrinsic distance of the whole lattice is the passage time. -/
theorem sideDist_univ (ω : Config) (a b : ℤ × ℤ) :
    sideDist ω Set.univ a b = ((passageTime ω a b : NNReal) : ENNReal) := by
  have hconn : grid.Connected := by
    have : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
    rw [this]
    exact Planar.squareLattice_connected
  have : Nonempty (grid.Walk a b) := hconn.preconnected a b
  simp [sideDist, passageTime, ENNReal.coe_iInf]

end AhlbergHoffman.A2
