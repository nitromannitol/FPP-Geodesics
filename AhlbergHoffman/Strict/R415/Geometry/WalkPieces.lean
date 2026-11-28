/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Geometry.Exits
public import AhlbergHoffman.Strict.Roads.IntegerPrimitive
public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic

/-! # Occurrence pieces and the occurrence-time curve of a finite lattice walk

A finite walk `P` (in the
application: the selected geodesic from `0` to `x_n^⋆`) is cut at integer occurrence
times. Each piece is the actual subwalk between two visits, with repeated vertices and
traversal order retained, and the piece costs telescope exactly to the walk cost.

The occurrence-time curve interpolates the visited vertices linearly between integer
times; its frame coordinates at microscopic scale `n` are Lipschitz with constant
`frameStepBound frame / n`. Hence the generic exit marks and fine partitions of
`Geometry/Exits.lean` apply to the actual walk, and the whole curve stays in a box of
size proportional to the walk length.

Only Mathlib's `Walk.take` and `Walk.drop` are used; no bi-infinite extension of `P` as a
`ParametrizedWalk` is needed. Edge
weights enter only as a plain configuration `ω : Config`; no measure appears.
-/

@[expose] public noncomputable section

open Set SimpleGraph
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Geometry

/-! ### Costs of appended and copied walks -/

theorem walkCost_append_eq (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v)
    (q : grid.Walk v w) : walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, Walk.darts_append]

theorem walkCost_copy_eq (ω : Config) {u v u' v' : ℤ × ℤ} (p : grid.Walk u v) (hu : u = u')
    (hv : v = v') : walkCost ω (p.copy hu hv) = walkCost ω p := by
  subst hu hv
  rfl

/-! ### Occurrence pieces -/

/-- The occurrence piece of `P` between its visits number `i ≤ j`: the actual subwalk
`(P.drop i).take (j - i)`, with repeated vertices and traversal order retained. -/
def walkPiece {u v : ℤ × ℤ} (P : grid.Walk u v) {i j : ℕ} (hij : i ≤ j) :
    grid.Walk (P.getVert i) (P.getVert j) :=
  ((P.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hij])

theorem walkPiece_length {u v : ℤ × ℤ} (P : grid.Walk u v) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ P.length) : (walkPiece P hij).length = j - i := by
  simp only [walkPiece, Walk.length_copy, Walk.take_length, Walk.drop_length]
  omega

/-- The prefix cost through visit `j` splits at any earlier visit `i`. -/
theorem walkCost_take_eq_add (ω : Config) {u v : ℤ × ℤ} (P : grid.Walk u v) {i j : ℕ}
    (hij : i ≤ j) :
    walkCost ω (P.take j) = walkCost ω (P.take i) + walkCost ω (walkPiece P hij) := by
  have hk : i + (j - i) = j := Nat.add_sub_cancel' hij
  have h := congrArg (fun q => walkCost ω q) (P.take_add_eq i (j - i))
  simp only [walkCost_copy_eq, walkCost_append_eq] at h
  rw [walkPiece, walkCost_copy_eq, ← h]
  exact (congrArg (fun k => walkCost ω (P.take k)) hk).symm

/-- The cost of a piece is a difference of prefix costs. -/
theorem walkPiece_cost (ω : Config) {u v : ℤ × ℤ} (P : grid.Walk u v) {i j : ℕ}
    (hij : i ≤ j) :
    (walkCost ω (walkPiece P hij) : ℝ) = walkCost ω (P.take j) - walkCost ω (P.take i) := by
  rw [walkCost_take_eq_add ω P hij, NNReal.coe_add]
  ring

theorem walkCost_take_zero (ω : Config) {u v : ℤ × ℤ} (P : grid.Walk u v) :
    walkCost ω (P.take 0) = 0 := by
  rw [Walk.take_zero, walkCost_copy_eq]
  simp [walkCost]

theorem walkCost_take_length (ω : Config) {u v : ℤ × ℤ} (P : grid.Walk u v) :
    walkCost ω (P.take P.length) = walkCost ω P := by
  rw [Walk.take_of_length_le le_rfl, walkCost_copy_eq]

theorem fin_cost_telescope {M : ℕ} (f : Fin (M + 1) → ℝ) :
    (∑ i : Fin M, (f i.succ - f i.castSucc)) = f (Fin.last M) - f 0 := by
  induction M with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.fin_one_eq_zero, sub_self]
  | succ M ih =>
    have hh := ih (fun i => f i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero] at hh
    simp only [Fin.succ_castSucc, Fin.succ_last]
    linarith only [hh]

/-! ### The occurrence-time curve -/

/-- The vertex of `P` at integer occurrence time `k`, constant before `0` and after the
length. -/
def walkVertex {u v : ℤ × ℤ} (P : grid.Walk u v) (k : ℤ) : ℤ × ℤ := P.getVert k.toNat

theorem walkVertex_step {u v : ℤ × ℤ} (P : grid.Walk u v) (k : ℤ) :
    walkVertex P (k + 1) = walkVertex P k ∨ grid.Adj (walkVertex P k) (walkVertex P (k + 1)) := by
  rcases lt_or_ge k 0 with hk | hk
  · left
    simp only [walkVertex]
    rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos hk.le]
  rcases lt_or_ge k.toNat P.length with hl | hl
  · right
    have he : (k + 1).toNat = k.toNat + 1 := by omega
    simp only [walkVertex, he]
    exact P.adj_getVert_succ hl
  · left
    simp only [walkVertex]
    rw [P.getVert_of_length_le hl, P.getVert_of_length_le (by omega)]

/-- The fixed lattice-step constant of a frame. -/
def frameStepBound (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) : ℝ :=
  ‖frame (toPlane (1, 0))‖ + ‖frame (toPlane (0, 1))‖ + 1

theorem one_le_frameStepBound (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) : 1 ≤ frameStepBound frame := by
  unfold frameStepBound
  linarith [norm_nonneg (frame (toPlane (1, 0))), norm_nonneg (frame (toPlane (0, 1)))]

theorem toPlane_add_eq (a b : ℤ × ℤ) : toPlane (a + b) = toPlane a + toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem norm_frame_step_le (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {x y : ℤ × ℤ}
    (hxy : grid.Adj x y) : ‖frame (toPlane y - toPlane x)‖ ≤ frameStepBound frame := by
  have hp (x y : ℤ × ℤ) (h : y = x + (1, 0) ∨ y = x + (0, 1)) :
      ‖frame (toPlane y - toPlane x)‖ ≤ frameStepBound frame := by
    rcases h with rfl | rfl <;> rw [toPlane_add_eq, add_sub_cancel_left] <;>
      unfold frameStepBound <;>
      linarith only [norm_nonneg (frame (toPlane (1, 0))), norm_nonneg (frame (toPlane (0, 1)))]
  rcases (show x ≠ y ∧ ((y = x + (1, 0) ∨ y = x + (0, 1)) ∨ (x = y + (1, 0) ∨ x = y + (0, 1)))
      from (SimpleGraph.fromRel_adj _ _ _).mp hxy).2 with h | h
  · exact hp x y h
  · rw [map_sub, norm_sub_rev, ← map_sub]
    exact hp y x h

/-- The frame coordinates, at microscopic scale `n`, of the occurrence-time curve of `P`:
coordinatewise linear interpolation of the visited vertices. -/
def walkCoordinates (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) {u v : ℤ × ℤ}
    (P : grid.Walk u v) (t : ℝ) : Fin 2 → ℝ :=
  fun c => Roads.interpolateSequence (fun k => frame ((1 / n) • toPlane (walkVertex P k)) c) t

theorem interpolateSequence_intCast (f : ℤ → ℝ) (k : ℤ) :
    Roads.interpolateSequence f k = f k := by
  simp [Roads.interpolateSequence]

/-- At integer occurrence times the curve is at the visited vertex. -/
theorem walkCoordinates_natCast (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) {u v : ℤ × ℤ}
    (P : grid.Walk u v) (k : ℕ) :
    walkCoordinates frame n P k = frame ((1 / n) • toPlane (P.getVert k)) := by
  funext c
  have h := interpolateSequence_intCast
    (fun k => frame ((1 / n) • toPlane (walkVertex P k)) c) (k : ℤ)
  rw [Int.cast_natCast] at h
  change Roads.interpolateSequence (fun k => frame ((1 / n) • toPlane (walkVertex P k)) c)
    (k : ℝ) = _
  rw [h]
  simp only [walkVertex, Int.toNat_natCast]

theorem interpolateSequence_linear (f : ℤ → ℝ) (a b t : ℝ) :
    Roads.interpolateSequence (fun k => a * (k : ℝ) + b * f k) t =
      a * t + b * Roads.interpolateSequence f t := by
  simp only [Roads.interpolateSequence, Int.cast_add, Int.cast_one]
  ring

theorem interpolateSequence_increment_le (f : ℤ → ℝ) {K : ℝ}
    (hstep : ∀ k, |f (k + 1) - f k| ≤ K) {u v : ℝ} (huv : u ≤ v) :
    |Roads.interpolateSequence f v - Roads.interpolateSequence f u| ≤ K * (v - u) := by
  have hp : Monotone (fun k : ℤ => K * (k : ℝ) + f k) := by
    apply monotone_int_of_le_succ
    intro k
    have hh := (abs_le.mp (hstep k)).1
    simp only [Int.cast_add, Int.cast_one]
    linarith only [hh]
  have hm : Monotone (fun k : ℤ => K * (k : ℝ) + (-1) * f k) := by
    apply monotone_int_of_le_succ
    intro k
    have hh := (abs_le.mp (hstep k)).2
    simp only [Int.cast_add, Int.cast_one]
    linarith only [hh]
  have hp' := Roads.monotone_interpolateSequence hp huv
  have hm' := Roads.monotone_interpolateSequence hm huv
  have he (t : ℝ) : Roads.interpolateSequence (fun k : ℤ => K * (k : ℝ) + f k) t =
      K * t + Roads.interpolateSequence f t := by
    simpa only [one_mul] using interpolateSequence_linear f K 1 t
  rw [he, he] at hp'
  rw [interpolateSequence_linear, interpolateSequence_linear] at hm'
  exact abs_le.mpr ⟨by linarith only [hp'], by linarith only [hm']⟩

theorem lipschitz_interpolateSequence (f : ℤ → ℝ) (K : ℝ≥0)
    (hstep : ∀ k, |f (k + 1) - f k| ≤ (K : ℝ)) :
    LipschitzWith K (Roads.interpolateSequence f) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rcases le_total u v with huv | hvu
  · have hh := interpolateSequence_increment_le f hstep huv
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (Roads.interpolateSequence f u),
      abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hh
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact interpolateSequence_increment_le f hstep hvu

/-- The speed of the occurrence-time curve in frame coordinates. -/
def walkSpeed (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℝ} (hn : 0 < n) : ℝ≥0 :=
  ⟨frameStepBound frame / n, div_nonneg ((zero_le_one).trans (one_le_frameStepBound frame)) hn.le⟩

/-- The occurrence-time curve is Lipschitz in the sup norm of frame coordinates, with
constant `frameStepBound frame / n`, also across repeated vertices and the constant
extensions. -/
theorem walkCoordinates_lipschitz (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℝ} (hn : 0 < n)
    {u v : ℤ × ℤ} (P : grid.Walk u v) :
    LipschitzWith (walkSpeed frame hn) (walkCoordinates frame n P) := by
  have hnorm (k : ℤ) : ‖frame ((1 / n) • (toPlane (walkVertex P (k + 1)) -
      toPlane (walkVertex P k)))‖ ≤ (walkSpeed frame hn : ℝ) := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hn.le)]
    have hstep : ‖frame (toPlane (walkVertex P (k + 1)) - toPlane (walkVertex P k))‖ ≤
        frameStepBound frame := by
      rcases walkVertex_step P k with he | hadj
      · rw [he, sub_self, map_zero, norm_zero]
        exact (zero_le_one).trans (one_le_frameStepBound frame)
      · exact norm_frame_step_le frame hadj
    calc
      _ ≤ (1 / n) * frameStepBound frame :=
        mul_le_mul_of_nonneg_left hstep (one_div_nonneg.mpr hn.le)
      _ = _ := by change _ = frameStepBound frame / n; ring
  have hcoord (c : Fin 2) : LipschitzWith (walkSpeed frame hn)
      (Roads.interpolateSequence (fun k => frame ((1 / n) • toPlane (walkVertex P k)) c)) := by
    apply lipschitz_interpolateSequence
    intro k
    have hh := (norm_le_pi_norm (frame ((1 / n) •
      (toPlane (walkVertex P (k + 1)) - toPlane (walkVertex P k)))) c).trans (hnorm k)
    simpa only [smul_sub, map_sub, Pi.sub_apply, Real.norm_eq_abs] using hh
  apply LipschitzWith.of_dist_le_mul
  intro s t
  apply (dist_pi_le_iff (mul_nonneg (walkSpeed frame hn).coe_nonneg dist_nonneg)).mpr
  intro c
  exact (hcoord c).dist_le_mul s t

/-- A walk from the origin stays, at every occurrence time in `[0, length]`, within
`(frameStepBound/n)·length` of the origin in frame coordinates. -/
theorem walkCoordinates_norm_le (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℝ} (hn : 0 < n)
    {v : ℤ × ℤ} (P : grid.Walk 0 v) {t : ℝ} (ht : t ∈ Icc 0 (P.length : ℝ)) :
    ‖walkCoordinates frame n P t‖ ≤ frameStepBound frame / n * P.length := by
  have hlip := (walkCoordinates_lipschitz frame hn P).dist_le_mul t 0
  have h0 : walkCoordinates frame n P 0 = 0 := by
    have h := walkCoordinates_natCast frame n P 0
    simp only [Nat.cast_zero, Walk.getVert_zero] at h
    rw [h]
    have hz : toPlane (0 : ℤ × ℤ) = 0 := by
      ext i
      fin_cases i <;> simp [toPlane]
    rw [hz, smul_zero, map_zero]
  rw [h0, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hlip
  have hs : (0 : ℝ) ≤ frameStepBound frame / n := (walkSpeed frame hn).coe_nonneg
  exact hlip.trans (mul_le_mul_of_nonneg_left ht.2 hs)

end AhlbergHoffman.Strict.R415.Geometry
