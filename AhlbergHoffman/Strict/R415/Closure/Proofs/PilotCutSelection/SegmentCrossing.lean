/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Geometry.RoadMeeting
public import AhlbergHoffman.Strict.R415.Geometry.WalkPieces
import AhlbergHoffman.Infra.RayGlue
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # A finite lattice segment crossing a tracked road meets it

Let `T` be a linear functional on the plane and let a road `S` lie in the strip
`|T − L| ≤ ε` while tracking a line whose direction `b ≠ 0` has `T b = 0`. A finite lattice
sequence `v 0, …, v len` starting below the strip and ending above it meets the road at one of
its own vertices (`exists_meet_of_crossing`; `exists_meet_of_crossing'` for the other order).
The sequence is extended by two straight lattice rays in a unit direction `E` with `T E > 0`
(`rayExtend`); the extension tracks the line through `E` with a bounded error
(`rayExtend_tracking`), so the two-sided meeting lemma gives a common vertex. Along the
rays `T` moves away from the strip, so the common vertex is on the finite part.
-/

@[expose] public noncomputable section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

/-! ### Straight ray extensions -/

/-- A finite lattice sequence `v 0, …, v len`, extended by the rays `v 0 + i E` (`i < 0`)
and `v len + (i − len) E` (`i > len`). -/
def rayExtend (v : ℕ → ℤ × ℤ) (len : ℕ) (E : ℤ × ℤ) (i : ℤ) : ℤ × ℤ :=
  if i < 0 then v 0 + i • E else if i ≤ len then v i.toNat else v len + (i - len) • E

theorem rayExtend_neg (v : ℕ → ℤ × ℤ) (len : ℕ) (E : ℤ × ℤ) {i : ℤ} (h : i < 0) :
    rayExtend v len E i = v 0 + i • E := ite_eq_left h

theorem rayExtend_mid (v : ℕ → ℤ × ℤ) (len : ℕ) (E : ℤ × ℤ) {i : ℤ} (h0 : 0 ≤ i)
    (h1 : i ≤ len) : rayExtend v len E i = v i.toNat := by
  rw [rayExtend, ite_eq_right (not_lt.mpr h0), ite_eq_left h1]

theorem rayExtend_pos (v : ℕ → ℤ × ℤ) (len : ℕ) (E : ℤ × ℤ) {i : ℤ} (h : (len : ℤ) < i) :
    rayExtend v len E i = v len + (i - len) • E := by
  rw [rayExtend, ite_eq_right (by omega), ite_eq_right (not_le.mpr h)]

theorem adj_add_unit {E : ℤ × ℤ} (hE : |E.1| + |E.2| = 1) (x : ℤ × ℤ) :
    squareLattice.Adj x (x + E) := by
  rw [squareLattice_adj, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, sub_add_cancel_left,
    abs_neg, abs_neg]
  exact hE

theorem rayExtend_adj (v : ℕ → ℤ × ℤ) (len : ℕ) {E : ℤ × ℤ} (hE : |E.1| + |E.2| = 1)
    (hv : ∀ i < len, grid.Adj (v i) (v (i + 1))) (i : ℤ) :
    squareLattice.Adj (rayExtend v len E i) (rayExtend v len E (i + 1)) := by
  rcases lt_or_ge i (-1) with h | h
  · rw [rayExtend_neg v len E (by omega), rayExtend_neg v len E (by omega), add_zsmul, one_zsmul,
      ← add_assoc]
    exact adj_add_unit hE _
  rcases eq_or_lt_of_le h with h | h
  · rw [← h, show (-1 : ℤ) + 1 = 0 by norm_num, rayExtend_neg v len E (by norm_num),
      rayExtend_mid v len E le_rfl (Nat.cast_nonneg len)]
    have he : v (0 : ℤ).toNat = (v 0 + (-1 : ℤ) • E) + E := by
      simp only [Int.toNat_zero, neg_one_zsmul, neg_add_cancel_right]
    rw [he]
    exact adj_add_unit hE _
  rcases lt_trichotomy i len with h2 | h2 | h2
  · rw [rayExtend_mid v len E (by omega) h2.le, rayExtend_mid v len E (by omega) (by omega)]
    have ht : (i + 1).toNat = i.toNat + 1 := by omega
    rw [ht, ← Glue.grid_eq_squareLattice]
    exact hv i.toNat (by omega)
  · rw [h2, rayExtend_mid v len E (Nat.cast_nonneg len) le_rfl,
      rayExtend_pos v len E (by omega), Int.toNat_natCast,
      show ((len : ℤ) + 1 - len) = 1 by ring, one_zsmul]
    exact adj_add_unit hE _
  · rw [rayExtend_pos v len E h2, rayExtend_pos v len E (by omega),
      show i + 1 - (len : ℤ) = (i - len) + 1 by ring, add_zsmul, one_zsmul, ← add_assoc]
    exact adj_add_unit hE _

/-- The extension tracks the line through `E` with a bounded error. -/
theorem rayExtend_tracking (v : ℕ → ℤ × ℤ) (len : ℕ) {E : ℤ × ℤ} (hE : |E.1| + |E.2| = 1) :
    ∃ C : ℝ, ∀ i : ℤ, |((rayExtend v len E i).1 : ℝ) - (E.1 : ℝ) * (i : ℝ)| ≤ C ∧
      |((rayExtend v len E i).2 : ℝ) - (E.2 : ℝ) * (i : ℝ)| ≤ C := by
  set B : ℝ := ∑ j ∈ Finset.range (len + 1), (|((v j).1 : ℝ)| + |((v j).2 : ℝ)|) with hB
  have hBj : ∀ j ≤ len, |((v j).1 : ℝ)| ≤ B ∧ |((v j).2 : ℝ)| ≤ B := by
    intro j hj
    have hle : |((v j).1 : ℝ)| + |((v j).2 : ℝ)| ≤ B :=
      Finset.single_le_sum (f := fun j => |((v j).1 : ℝ)| + |((v j).2 : ℝ)|)
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
    exact ⟨by linarith [abs_nonneg ((v j).2 : ℝ)], by linarith [abs_nonneg ((v j).1 : ℝ)]⟩
  have hE1 : |(E.1 : ℝ)| ≤ 1 := by
    have : |E.1| ≤ 1 := by linarith [abs_nonneg E.2]
    exact_mod_cast this
  have hE2 : |(E.2 : ℝ)| ≤ 1 := by
    have : |E.2| ≤ 1 := by linarith [abs_nonneg E.1]
    exact_mod_cast this
  have hlen : (0 : ℝ) ≤ len := Nat.cast_nonneg len
  -- `|E_c · x| ≤ len` for `0 ≤ x ≤ len`
  have hmul : ∀ (e x : ℝ), |e| ≤ 1 → 0 ≤ x → x ≤ len → -(len : ℝ) ≤ e * x ∧ e * x ≤ len := by
    intro e x he hx0 hxl
    have h1 : |e * x| ≤ len := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact (mul_le_of_le_one_left hx0 he).trans hxl
    exact ⟨by linarith [(abs_le.mp h1).1], (abs_le.mp h1).2⟩
  refine ⟨B + len, fun i => ?_⟩
  rcases lt_or_ge i 0 with h | h
  · rw [rayExtend_neg v len E h]
    have h0 := hBj 0 (Nat.zero_le _)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Int.cast_add, Int.cast_mul]
    constructor
    · rw [show ((v 0).1 : ℝ) + (i : ℝ) * (E.1 : ℝ) - (E.1 : ℝ) * (i : ℝ) = (v 0).1 by ring]
      linarith [h0.1]
    · rw [show ((v 0).2 : ℝ) + (i : ℝ) * (E.2 : ℝ) - (E.2 : ℝ) * (i : ℝ) = (v 0).2 by ring]
      linarith [h0.2]
  rcases le_or_gt i len with h2 | h2
  · rw [rayExtend_mid v len E h h2]
    have hj := hBj i.toNat (by omega)
    have hi0 : (0 : ℝ) ≤ i := by exact_mod_cast h
    have hil : (i : ℝ) ≤ len := by exact_mod_cast h2
    have m1 := hmul _ _ hE1 hi0 hil
    have m2 := hmul _ _ hE2 hi0 hil
    have a1 := abs_le.mp hj.1
    have a2 := abs_le.mp hj.2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [rayExtend_pos v len E h2]
    have hj := hBj len le_rfl
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    have m1 := hmul _ _ hE1 hlen le_rfl
    have m2 := hmul _ _ hE2 hlen le_rfl
    have a1 := abs_le.mp hj.1
    have a2 := abs_le.mp hj.2
    constructor
    · rw [show ((v len).1 : ℝ) + ((i : ℝ) - len) * (E.1 : ℝ) - (E.1 : ℝ) * (i : ℝ) =
        (v len).1 - (E.1 : ℝ) * len by ring]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [show ((v len).2 : ℝ) + ((i : ℝ) - len) * (E.2 : ℝ) - (E.2 : ℝ) * (i : ℝ) =
        (v len).2 - (E.2 : ℝ) * len by ring]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### A unit lattice direction transverse to the road -/

theorem toPlane_eq_comb (z : ℤ × ℤ) :
    toPlane z = (z.1 : ℝ) • toPlane (1, 0) + (z.2 : ℝ) • toPlane (0, 1) := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem plane_eq_comb (b : Plane) : b = b 0 • toPlane (1, 0) + b 1 • toPlane (0, 1) := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem exists_unit_direction (T : Plane →ₗ[ℝ] ℝ) (b : Plane) (hTb : T b = 0) (hb : b ≠ 0)
    (hT : T (toPlane (1, 0)) ≠ 0 ∨ T (toPlane (0, 1)) ≠ 0) :
    ∃ E : ℤ × ℤ, |E.1| + |E.2| = 1 ∧ 0 < T (toPlane E) ∧
      (E.1 : ℝ) * b 1 - (E.2 : ℝ) * b 0 ≠ 0 := by
  have hbT : b 0 * T (toPlane (1, 0)) + b 1 * T (toPlane (0, 1)) = 0 := by
    rw [← hTb]
    conv_rhs => rw [plane_eq_comb b]
    simp only [map_add, map_smul, smul_eq_mul]
  have hzero : b 0 = 0 → b 1 = 0 → False := by
    intro h0 h1
    apply hb
    rw [plane_eq_comb b, h0, h1, zero_smul, zero_smul, add_zero]
  have hm1 : toPlane ((-1 : ℤ), (0 : ℤ)) = -toPlane (1, 0) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have hm2 : toPlane ((0 : ℤ), (-1 : ℤ)) = -toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  rcases hT with h | h
  · have hb1 : b 1 ≠ 0 := by
      intro h1
      rw [h1, zero_mul, add_zero] at hbT
      exact hzero ((mul_eq_zero.mp hbT).resolve_right h) h1
    rcases lt_or_gt_of_ne h with hneg | hpos
    · refine ⟨(-1, 0), by norm_num, ?_, ?_⟩
      · rw [hm1, map_neg]
        linarith
      · simpa using hb1
    · refine ⟨(1, 0), by norm_num, hpos, ?_⟩
      simpa using hb1
  · have hb0 : b 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hbT
      exact hzero h0 ((mul_eq_zero.mp hbT).resolve_right h)
    rcases lt_or_gt_of_ne h with hneg | hpos
    · refine ⟨(0, -1), by norm_num, ?_, ?_⟩
      · rw [hm2, map_neg]
        linarith
      · simpa using hb0
    · refine ⟨(0, 1), by norm_num, hpos, ?_⟩
      simpa using hb0

/-! ### Crossing a tracked road -/

/-- **A lattice segment crossing the strip of a tracked road meets the road** at one of its own
vertices. -/
theorem exists_meet_of_crossing (T : Plane →ₗ[ℝ] ℝ) (S : ParametrizedWalk) (b : Plane)
    {D L ε : ℝ} (hTb : T b = 0) (hb : b ≠ 0) (hS : ∀ i : ℤ, ‖walkPoint S i - S.1.2 i • b‖ ≤ D)
    (hstrip : ∀ i : ℤ, |T (toPlane (S.1.1 i)) - L| ≤ ε)
    (v : ℕ → ℤ × ℤ) (len : ℕ) (hv : ∀ i < len, grid.Adj (v i) (v (i + 1)))
    (h0 : T (toPlane (v 0)) < L - ε) (h1 : L + ε < T (toPlane (v len))) :
    ∃ i ≤ len, ∃ j : ℤ, S.1.1 j = v i := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hstrip 0)
  have hT : T (toPlane (1, 0)) ≠ 0 ∨ T (toPlane (0, 1)) ≠ 0 := by
    by_contra hc
    push Not at hc
    have hz : ∀ z : ℤ × ℤ, T (toPlane z) = 0 := by
      intro z
      rw [toPlane_eq_comb z, map_add, map_smul, map_smul, hc.1, hc.2, smul_zero, smul_zero,
        add_zero]
    rw [hz] at h0 h1
    linarith
  obtain ⟨E, hE, hTE, hdet⟩ := exists_unit_direction T b hTb hb hT
  obtain ⟨C, hC⟩ := rayExtend_tracking v len hE
  have hq (i : ℤ) : |((S.1.1 i).1 : ℝ) - b 0 * S.1.2 i| ≤ D ∧
      |((S.1.1 i).2 : ℝ) - b 1 * S.1.2 i| ≤ D := by
    constructor
    · have h := (PiLp.norm_apply_le (walkPoint S i - S.1.2 i • b) 0).trans (hS i)
      simpa only [P1.walkPoint_int, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toPlane, Matrix.cons_val_zero, Real.norm_eq_abs, mul_comm] using h
    · have h := (PiLp.norm_apply_le (walkPoint S i - S.1.2 i • b) 1).trans (hS i)
      simpa only [P1.walkPoint_int, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toPlane, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, mul_comm] using h
  obtain ⟨i, j, hij⟩ := P1.twoSided_meet_of_tracking (rayExtend v len E) S.1.1
    (rayExtend_adj v len hE hv)
    (fun i => by rw [← Glue.grid_eq_squareLattice]; exact S.2.1 i)
    (fun i : ℤ => (i : ℝ)) (fun i => S.1.2 i)
    (tendsto_intCast_atBot_iff.mpr tendsto_id) tendsto_intCast_atTop_atTop
    (P1.road_clock_int_atBot S) (P1.road_clock_int_atTop S)
    ((E.1 : ℝ), (E.2 : ℝ)) (b 0, b 1) C D hdet hC hq
  have hTj := abs_le.mp (hstrip j)
  rcases lt_or_ge i 0 with hi | hi
  · exfalso
    have hval : T (toPlane (rayExtend v len E i)) =
        T (toPlane (v 0)) + (i : ℝ) * T (toPlane E) := by
      rw [rayExtend_neg v len E hi, Geometry.toPlane_add_eq, R418.toPlane_zsmul, map_add,
        map_smul, smul_eq_mul]
    rw [hij] at hval
    have hneg : (i : ℝ) * T (toPlane E) < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast hi) hTE
    linarith [hTj.1]
  rcases le_or_gt i len with hi2 | hi2
  · refine ⟨i.toNat, by omega, j, ?_⟩
    rw [← rayExtend_mid v len E hi hi2, hij]
  · exfalso
    have hval : T (toPlane (rayExtend v len E i)) =
        T (toPlane (v len)) + ((i : ℝ) - len) * T (toPlane E) := by
      rw [rayExtend_pos v len E hi2, Geometry.toPlane_add_eq, R418.toPlane_zsmul, map_add,
        map_smul, smul_eq_mul]
      push_cast
      ring
    rw [hij] at hval
    have hlt : (len : ℝ) < i := by exact_mod_cast hi2
    have hpos : 0 < ((i : ℝ) - len) * T (toPlane E) := mul_pos (by linarith) hTE
    linarith [hTj.2]

/-- The same crossing, from above the strip to below it. -/
theorem exists_meet_of_crossing' (T : Plane →ₗ[ℝ] ℝ) (S : ParametrizedWalk) (b : Plane)
    {D L ε : ℝ} (hTb : T b = 0) (hb : b ≠ 0) (hS : ∀ i : ℤ, ‖walkPoint S i - S.1.2 i • b‖ ≤ D)
    (hstrip : ∀ i : ℤ, |T (toPlane (S.1.1 i)) - L| ≤ ε)
    (v : ℕ → ℤ × ℤ) (len : ℕ) (hv : ∀ i < len, grid.Adj (v i) (v (i + 1)))
    (h0 : L + ε < T (toPlane (v 0))) (h1 : T (toPlane (v len)) < L - ε) :
    ∃ i ≤ len, ∃ j : ℤ, S.1.1 j = v i := by
  refine exists_meet_of_crossing (-T) S b (D := D) (L := -L) (ε := ε)
    (by rw [LinearMap.neg_apply, hTb, neg_zero]) hb hS (fun i => ?_) v len hv ?_ ?_
  · rw [LinearMap.neg_apply, show -T (toPlane (S.1.1 i)) - -L = -(T (toPlane (S.1.1 i)) - L) by
      ring, abs_neg]
    exact hstrip i
  · rw [LinearMap.neg_apply]
    linarith
  · rw [LinearMap.neg_apply]
    linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
