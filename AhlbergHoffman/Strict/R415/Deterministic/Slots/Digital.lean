/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Bands
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Strict.MI.MetricGraph.Interpolation
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Deterministic lattice segments for fallback walks

A deterministic lattice staircase near a straight line. Bounded slot versions need
prescribed connecting walks that do not test a global tracking event.

The staircase distributes horizontal and vertical unit steps by floors, so every
step is a genuine lattice edge, and each coordinate stays within one lattice unit
of the straight line. `latticeSegment x y` is an actual walk from `x` to `y`, every
vertex of which is within Euclidean distance two of the segment `[x, y]`. Hence it
respects every linear strip whose endpoint values have padding `2‖Z‖/n`.
No statement involves a measure.
-/

@[expose] public noncomputable section

open AhlbergHoffman.Planar Set

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### The staircase -/

def directionSign (x : ℝ) : ℤ := if x < 0 then -1 else 1

theorem directionSign_mul_abs (x : ℝ) : (directionSign x : ℝ) * |x| = x := by
  unfold directionSign
  split_ifs with h
  · rw [abs_of_neg h]
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]
  · rw [abs_of_nonneg (le_of_not_gt h)]
    simp only [Int.cast_one, one_mul]

theorem directionSign_mul_self (x : ℝ) : (directionSign x : ℝ) * x = |x| := by
  unfold directionSign
  split_ifs with h
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg h]
  · simp only [Int.cast_one, one_mul, abs_of_nonneg (le_of_not_gt h)]

theorem directionSign_sq (x : ℝ) : directionSign x * directionSign x = 1 := by
  unfold directionSign
  split <;> norm_num

def digitalVertex (θ : ℝ) (sx sy i : ℤ) : ℤ × ℤ :=
  (sx * ⌊θ * i⌋, sy * (i - ⌊θ * i⌋))

theorem digitalVertex_adjacent (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (sx sy : ℤ) (hsx : sx = -1 ∨ sx = 1) (hsy : sy = -1 ∨ sy = 1) (i : ℤ) :
    grid.Adj (digitalVertex θ sx sy i) (digitalVertex θ sx sy (i + 1)) := by
  have hlo : ⌊θ * (i : ℝ)⌋ ≤ ⌊θ * ((i : ℝ) + 1)⌋ :=
    Int.floor_mono (by nlinarith only [hθ])
  have hhi : ⌊θ * ((i : ℝ) + 1)⌋ ≤ ⌊θ * (i : ℝ)⌋ + 1 := by
    calc ⌊θ * ((i : ℝ) + 1)⌋ ≤ ⌊θ * (i : ℝ) + 1⌋ :=
        Int.floor_mono (by nlinarith only [hθ'])
      _ = _ := Int.floor_add_one _
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    simp only [digitalVertex, Int.cast_add, Int.cast_one, neg_one_mul, one_mul,
      grid, SimpleGraph.fromRel_adj, Prod.mk_add_mk, ne_eq, Prod.mk.injEq, add_zero] <;> omega

/-- Each coordinate differs from its linear target by at most one lattice unit. -/
theorem digitalVertex_error (θ : ℝ) (sx sy : ℤ)
    (hsx : sx = -1 ∨ sx = 1) (hsy : sy = -1 ∨ sy = 1) (i : ℤ) :
    |(digitalVertex θ sx sy i).1 - (sx : ℝ) * θ * i| ≤ 1 ∧
    |(digitalVertex θ sx sy i).2 - (sy : ℝ) * (1 - θ) * i| ≤ 1 := by
  have hlo := Int.floor_le (θ * (i : ℝ))
  have hhi := Int.lt_floor_add_one (θ * (i : ℝ))
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    simp only [digitalVertex, Int.cast_neg, Int.cast_one, Int.cast_sub,
      neg_one_mul, one_mul] <;> constructor <;> apply abs_le.mpr <;>
      constructor <;> nlinarith only [hlo, hhi]

theorem digitalVertex_add (θ : ℝ) (sx sy i k p : ℤ) (hp : θ * (k : ℝ) = p) :
    digitalVertex θ sx sy (i + k) = digitalVertex θ sx sy i + (sx * p, sy * (k - p)) := by
  have hf : ⌊θ * ((i + k : ℤ) : ℝ)⌋ = ⌊θ * (i : ℝ)⌋ + p := by
    rw [Int.cast_add, mul_add, hp, Int.floor_add_intCast]
  simp only [digitalVertex, hf, Prod.mk_add_mk]
  apply Prod.ext <;> ring

def directionLength (a : Plane) : ℝ := |a 0| + |a 1|

def directionFraction (a : Plane) : ℝ := |a 0| / directionLength a

theorem directionFraction_bounds (a : Plane) (ha : 0 < directionLength a) :
    0 ≤ directionFraction a ∧ directionFraction a ≤ 1 := by
  exact ⟨div_nonneg (abs_nonneg _) ha.le,
    (div_le_one ha).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩

theorem directionLength_pos_of_ne_zero (a : Plane) (ha : a ≠ 0) : 0 < directionLength a := by
  by_contra h
  have hL : |a 0| + |a 1| ≤ 0 := le_of_not_gt h
  have h0 : a 0 = 0 := abs_eq_zero.mp (le_antisymm
    (by linarith only [hL, abs_nonneg (a 1)]) (abs_nonneg _))
  have h1 : a 1 = 0 := abs_eq_zero.mp (le_antisymm
    (by linarith only [hL, abs_nonneg (a 0)]) (abs_nonneg _))
  apply ha
  ext i
  change a i = 0
  have hall : ∀ j : Fin 2, a j = 0 := Fin.forall_fin_two.mpr ⟨h0, h1⟩
  exact hall i

/-- The staircase vertex number `i` in direction `a`. -/
def straightVertex (a : Plane) (i : ℤ) : ℤ × ℤ :=
  digitalVertex (directionFraction a) (directionSign (a 0)) (directionSign (a 1)) i

theorem straightVertex_adjacent (a : Plane) (ha : 0 < directionLength a) (i : ℤ) :
    grid.Adj (straightVertex a i) (straightVertex a (i + 1)) := by
  obtain ⟨hθ, hθ'⟩ := directionFraction_bounds a ha
  apply digitalVertex_adjacent _ hθ hθ'
  all_goals unfold directionSign; split <;> simp only [or_true, true_or]

theorem straightVertex_error (a : Plane) (ha : 0 < directionLength a) (i : ℤ) :
    |(straightVertex a i).1 - (i : ℝ) / directionLength a * a 0| ≤ 1 ∧
    |(straightVertex a i).2 - (i : ℝ) / directionLength a * a 1| ≤ 1 := by
  have hs (x : ℝ) : directionSign x = -1 ∨ directionSign x = 1 := by
    unfold directionSign
    split <;> simp only [or_true, true_or]
  have h := digitalVertex_error (directionFraction a) (directionSign (a 0))
    (directionSign (a 1)) (hs _) (hs _) i
  have he0 : (directionSign (a 0) : ℝ) * directionFraction a * i =
      (i : ℝ) / directionLength a * a 0 := by
    dsimp only [directionFraction]
    calc (directionSign (a 0) : ℝ) * (|a 0| / directionLength a) * i =
        ((directionSign (a 0) : ℝ) * |a 0|) * i / directionLength a := by ring
      _ = _ := by rw [directionSign_mul_abs]; ring
  have he1 : (directionSign (a 1) : ℝ) * (1 - directionFraction a) * i =
      (i : ℝ) / directionLength a * a 1 := by
    have hfrac : 1 - directionFraction a = |a 1| / directionLength a := by
      apply (eq_div_iff ha.ne').mpr
      dsimp only [directionFraction]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
      unfold directionLength
      ring
    rw [hfrac]
    calc (directionSign (a 1) : ℝ) * (|a 1| / directionLength a) * i =
        ((directionSign (a 1) : ℝ) * |a 1|) * i / directionLength a := by ring
      _ = _ := by rw [directionSign_mul_abs]; ring
  simpa only [straightVertex, he0, he1] using h

/-- The number of staircase steps of a lattice displacement `z = t a`. -/
def staircasePeriod (a : Plane) (z : ℤ × ℤ) : ℤ :=
  directionSign (a 0) * z.1 + directionSign (a 1) * z.2

theorem staircasePeriod_cast (a : Plane) (z : ℤ × ℤ) (t : ℝ)
    (hz : toPlane z = t • a) : (staircasePeriod a z : ℝ) = t * directionLength a := by
  have h0 := congrArg (fun x : Plane => x 0) hz
  have h1 := congrArg (fun x : Plane => x 1) hz
  change (z.1 : ℝ) = t * a 0 at h0
  change (z.2 : ℝ) = t * a 1 at h1
  simp only [staircasePeriod, Int.cast_add, Int.cast_mul, h0, h1]
  calc _ = t * ((directionSign (a 0) : ℝ) * a 0 + (directionSign (a 1) : ℝ) * a 1) := by ring
    _ = _ := by rw [directionSign_mul_self, directionSign_mul_self]; rfl

theorem straightVertex_period (a : Plane) (ha : 0 < directionLength a)
    (z : ℤ × ℤ) (t : ℝ) (hz : toPlane z = t • a) (i : ℤ) :
    straightVertex a (i + staircasePeriod a z) = straightVertex a i + z := by
  have h0 := congrArg (fun x : Plane => x 0) hz
  change (z.1 : ℝ) = t * a 0 at h0
  have hp : directionFraction a * (staircasePeriod a z : ℝ) =
      ((directionSign (a 0) * z.1 : ℤ) : ℝ) := by
    rw [staircasePeriod_cast a z t hz, Int.cast_mul, h0]
    dsimp only [directionFraction]
    calc _ = t * |a 0| := by field_simp
      _ = _ := by rw [mul_left_comm, directionSign_mul_self]
  have h := digitalVertex_add (directionFraction a) (directionSign (a 0))
    (directionSign (a 1)) i (staircasePeriod a z) (directionSign (a 0) * z.1) hp
  have he : (directionSign (a 0) * (directionSign (a 0) * z.1),
      directionSign (a 1) * (staircasePeriod a z - directionSign (a 0) * z.1)) = z := by
    apply Prod.ext
    · simp only [← mul_assoc, directionSign_sq, one_mul]
    · simp only [staircasePeriod, add_sub_cancel_left, ← mul_assoc, directionSign_sq, one_mul]
  simpa only [straightVertex, he] using h

theorem straightVertex_zero (a : Plane) : straightVertex a 0 = 0 := by
  simp only [straightVertex, digitalVertex, Int.cast_zero, mul_zero, Int.floor_zero,
    sub_zero, Prod.zero_eq_mk]

theorem norm_le_abs_coordinates (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hd : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  calc ‖x‖ = ‖x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1)‖ := congrArg norm hd
    _ ≤ ‖x 0 • toPlane (1, 0)‖ + ‖x 1 • toPlane (0, 1)‖ := norm_add_le _ _
    _ = |x 0| + |x 1| := by
      simp [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_eq, toPlane, Fin.sum_univ_two]

/-! ### The digital segment between two lattice vertices -/

theorem digitalSegment_step (a : Plane) (ha : 0 < directionLength a) (x : ℤ × ℤ) (i : ℕ) :
    grid.Adj (straightVertex a (i : ℤ) + x) (straightVertex a ((i + 1 : ℕ) : ℤ) + x) := by
  exact (Bridge.shiftIso x).map_rel_iff.mpr
    (by simpa only [Nat.cast_add, Nat.cast_one] using straightVertex_adjacent a ha i)

def digitalSegment (x y : ℤ × ℤ) (ha : 0 < directionLength (toPlane (y - x))) : grid.Walk x y :=
  let a := toPlane (y - x)
  let m := staircasePeriod a (y - x)
  let f := fun i : ℕ => straightVertex a i + x
  let hf : ∀ i : ℕ, grid.Adj (f i) (f (i + 1)) := digitalSegment_step a ha x
  have hm : (0 : ℤ) ≤ m := by
    have hh := staircasePeriod_cast a (y - x) 1 (one_smul ℝ _).symm
    have heq : (m : ℝ) = directionLength a := by simpa only [one_mul] using hh
    have hpos : (0 : ℝ) ≤ m := ha.le.trans_eq heq.symm
    exact_mod_cast hpos
  (seqWalk f hf 0 m.toNat).copy
    (by simp only [f, Nat.cast_zero, straightVertex_zero, zero_add])
    (by
      change straightVertex a ((0 + m.toNat : ℕ) : ℤ) + x = y
      rw [Nat.zero_add, Int.toNat_of_nonneg hm]
      have hp := straightVertex_period a ha (y - x) 1 (one_smul ℝ _).symm 0
      simp only [zero_add, straightVertex_zero] at hp
      rw [hp]
      abel)

theorem digitalSegment_length (x y : ℤ × ℤ) (ha : 0 < directionLength (toPlane (y - x))) :
    (digitalSegment x y ha).length = (staircasePeriod (toPlane (y - x)) (y - x)).toNat := by
  simp only [digitalSegment, SimpleGraph.Walk.length_copy]
  exact length_seqWalk _ _ _ _

theorem digitalSegment_getVert (x y : ℤ × ℤ) (ha : 0 < directionLength (toPlane (y - x)))
    (i : ℕ) (hi : i ≤ (digitalSegment x y ha).length) :
    (digitalSegment x y ha).getVert i = straightVertex (toPlane (y - x)) i + x := by
  have hs : (digitalSegment x y ha).support =
      (List.range ((staircasePeriod (toPlane (y - x)) (y - x)).toNat + 1)).map
        (fun j : ℕ => straightVertex (toPlane (y - x)) j + x) := by
    unfold digitalSegment
    rw [SimpleGraph.Walk.support_copy]
    simpa only [zero_add] using support_seqWalk _ _ 0 _
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hi]
  simp only [hs, List.getElem_map, List.getElem_range]

theorem digitalSegment_near_segment (x y : ℤ × ℤ) (ha : 0 < directionLength (toPlane (y - x)))
    (i : ℕ) (hi : i ≤ (digitalSegment x y ha).length) :
    ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧
      ‖toPlane ((digitalSegment x y ha).getVert i) - ((1 - t) • toPlane x + t • toPlane y)‖ ≤ 2 := by
  let a := toPlane (y - x)
  let m := staircasePeriod a (y - x)
  have hm : (m : ℝ) = directionLength a := by
    simpa only [one_mul] using staircasePeriod_cast a (y - x) 1 (one_smul ℝ _).symm
  have hm₀ : (0 : ℤ) ≤ m := by exact_mod_cast hm.symm.le.trans' ha.le
  have hlen : ((digitalSegment x y ha).length : ℝ) = directionLength a := by
    rw [digitalSegment_length]
    change (((m.toNat : ℕ) : ℤ) : ℝ) = _
    rw [Int.toNat_of_nonneg hm₀, hm]
  let t := (i : ℝ) / directionLength a
  refine ⟨t, ⟨div_nonneg (Nat.cast_nonneg _) ha.le, (div_le_one ha).mpr ?_⟩, ?_⟩
  · exact (by exact_mod_cast hi : (i : ℝ) ≤ (digitalSegment x y ha).length).trans_eq hlen
  · rw [digitalSegment_getVert x y ha i hi, R418.toPlane_add]
    have he : toPlane (straightVertex a i) + toPlane x -
        ((1 - t) • toPlane x + t • toPlane y) = toPlane (straightVertex a i) - t • a := by
      dsimp only [a]
      rw [R418.toPlane_sub]
      module
    change ‖toPlane (straightVertex a i) + toPlane x - _‖ ≤ 2
    rw [he]
    have herr := straightVertex_error a ha i
    have h0 : |(toPlane (straightVertex a i) - t • a) 0| ≤ 1 := herr.1
    have h1 : |(toPlane (straightVertex a i) - t • a) 1| ≤ 1 := herr.2
    exact (norm_le_abs_coordinates _).trans (by linarith only [h0, h1])

theorem exists_walk_near_segment (x y : ℤ × ℤ) :
    ∃ p : grid.Walk x y, ∀ i ≤ p.length, ∃ t : ℝ, t ∈ Icc 0 1 ∧
      ‖toPlane (p.getVert i) - ((1 - t) • toPlane x + t • toPlane y)‖ ≤ 2 := by
  by_cases hxy : x = y
  · subst y
    refine ⟨.nil, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simpa only [SimpleGraph.Walk.length_nil, Nat.le_zero] using hi
    subst i
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp only [SimpleGraph.Walk.getVert_nil, sub_zero, one_smul, zero_smul, add_zero,
      sub_self, norm_zero, zero_le_two]
  · have ha : 0 < directionLength (toPlane (y - x)) := by
      apply directionLength_pos_of_ne_zero
      intro hzero
      have hz : y - x = 0 := MetricGraph.toPlane_injective (hzero.trans R418.toPlane_zero'.symm)
      exact hxy (sub_eq_zero.mp hz).symm
    exact ⟨digitalSegment x y ha, digitalSegment_near_segment x y ha⟩

/-- A fixed lattice walk from `x` to `y` near the segment `[x, y]`; it is the fallback
connection of the bounded slot versions. -/
def latticeSegment (x y : ℤ × ℤ) : grid.Walk x y := (exists_walk_near_segment x y).choose

end AhlbergHoffman.Strict.R415.Deterministic.Slots
