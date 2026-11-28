/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessDivergesAuxGeometry

/-!
# Helpers for the basic properties of the terminal filter

Deterministic geometry for `terminalFilter_basic` (Part III, Section 2).

* `termFilterAux_exists_shift`: a lattice translation maps a deep tail of `z → U` into any given tail;
* `termFilterAux_map_add_le`, `termFilterAux_map_add_eq`: translation invariance of the filter;
* `termFilterAux_tail_nonempty`: every tail contains a lattice point `round (R u)` (for `u ∈ U`);
* `termFilterAux_le_cofinite`: the filter escapes every finite set.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2 AhlbergHoffman

theorem termFilterAux_norm_le (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]

theorem termFilterAux_toPlane_zero (z : ℤ × ℤ) : toPlane z 0 = (z.1 : ℝ) := by
  simp [toPlane]

theorem termFilterAux_toPlane_one (z : ℤ × ℤ) : toPlane z 1 = (z.2 : ℝ) := by
  simp [toPlane]

theorem termFilterAux_abs_fst_le (z : ℤ × ℤ) : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
  have h := PiLp.norm_apply_le (toPlane z) 0
  rwa [termFilterAux_toPlane_zero, Real.norm_eq_abs] at h

theorem termFilterAux_abs_snd_le (z : ℤ × ℤ) : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
  have h := PiLp.norm_apply_le (toPlane z) 1
  rwa [termFilterAux_toPlane_one, Real.norm_eq_abs] at h

/-- A lattice point of sup norm `> n` has Euclidean norm `> n`. -/
theorem termFilterAux_lt_norm_of_lt_max {n : ℕ} {z : ℤ × ℤ} (h : (n : ℤ) < max |z.1| |z.2|) :
    (n : ℝ) < ‖toPlane z‖ := by
  rcases lt_max_iff.1 h with h1 | h1
  · have h2 : (n : ℝ) < |(z.1 : ℝ)| := by exact_mod_cast h1
    exact h2.trans_le (termFilterAux_abs_fst_le z)
  · have h2 : (n : ℝ) < |(z.2 : ℝ)| := by exact_mod_cast h1
    exact h2.trans_le (termFilterAux_abs_snd_le z)

/-- The sup norm of a lattice point is at most the Euclidean norm. -/
theorem termFilterAux_max_le_norm (z : ℤ × ℤ) : (max |(z.1 : ℝ)| |(z.2 : ℝ)|) ≤ ‖toPlane z‖ :=
  max_le (termFilterAux_abs_fst_le z) (termFilterAux_abs_snd_le z)

/-- The Euclidean norm of a lattice point is at most twice the sup norm. -/
theorem termFilterAux_norm_le_two_max (z : ℤ × ℤ) :
    ‖toPlane z‖ ≤ 2 * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
  refine (excessAux_norm_toPlane_le z).trans ?_
  have h1 := le_max_left |(z.1 : ℝ)| |(z.2 : ℝ)|
  have h2 := le_max_right |(z.1 : ℝ)| |(z.2 : ℝ)|
  linarith

/-- Translating a lattice point by `w` moves its direction by at most `2 ‖w‖ / ‖z‖`. -/
theorem termFilterAux_norm_unitDir_add_sub_le (z w : ℤ × ℤ) (hz : 0 < ‖toPlane z‖) :
    ‖unitDir (z + w) - unitDir z‖ ≤ 2 * ‖toPlane w‖ / ‖toPlane z‖ := by
  have hne : toPlane z ≠ 0 := norm_pos_iff.1 hz
  have h := excessAux_norm_unitDir_sub_le (a := toPlane (z + w)) hne
  have e : toPlane (z + w) - toPlane z = toPlane w := by
    rw [← excessAux_toPlane_sub]
    simp
  rw [e] at h
  exact h

/-- A translation by a fixed lattice vector `w` maps a deep tail of the terminal filter into any given
tail. -/
theorem termFilterAux_exists_shift (U : Set Plane) (w : ℤ × ℤ) (j : ℕ) :
    ∃ j' : ℕ, ∀ z ∈ terminalTail U (j' + 1), z + w ∈ terminalTail U (j + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * ‖toPlane w‖ + 1) * ((j : ℝ) + 1))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, |w.1| + |w.2| ≤ (m : ℤ) := ⟨(|w.1| + |w.2|).toNat, Int.self_le_toNat _⟩
  refine ⟨N + j + 1 + m, fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (((N + j + 1 + m : ℕ) + 1 : ℕ) : ℤ) < max |z.1| |z.2| := by exact_mod_cast hz1
  constructor
  · have h1 : ((j + 1 : ℕ) : ℤ) < max |(z + w).1| |(z + w).2| := by
      have a1 := abs_sub_abs_le_abs_sub z.1 (-w.1)
      have a2 := abs_sub_abs_le_abs_sub z.2 (-w.2)
      simp only [Prod.fst_add, Prod.snd_add, sub_neg_eq_add, abs_neg] at a1 a2 ⊢
      rcases lt_max_iff.1 hz1' with h | h
      · exact lt_max_of_lt_left (by push_cast at h ⊢; linarith [abs_nonneg w.1, abs_nonneg w.2])
      · exact lt_max_of_lt_right (by push_cast at h ⊢; linarith [abs_nonneg w.1, abs_nonneg w.2])
    exact_mod_cast h1
  · have hnorm : ((N + j + 1 + m : ℕ) + 1 : ℝ) < ‖toPlane z‖ := by
      have := termFilterAux_lt_norm_of_lt_max hz1'
      exact_mod_cast this
    have hpos : 0 < ‖toPlane z‖ := lt_of_le_of_lt (by positivity) hnorm
    have hdist := termFilterAux_norm_unitDir_add_sub_le z w hpos
    have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNz : (N : ℝ) + 1 ≤ ‖toPlane z‖ := by
      have : (N : ℝ) ≤ ((N + j + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + j + 1 + m)
      push_cast at hnorm this
      linarith
    have h1 : 2 * ‖toPlane w‖ / ‖toPlane z‖ ≤ 2 * ‖toPlane w‖ / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) hN0 hNz
    have h2 : Metric.infDist (unitDir (z + w)) U ≤
        Metric.infDist (unitDir z) U + dist (unitDir (z + w)) (unitDir z) :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm] at h2
    have h3 : 1 / (((N + j + 1 + m : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le hN0 ?_
      push_cast
      have : (0 : ℝ) ≤ (j : ℝ) + m := by positivity
      linarith
    have h4 : (2 * ‖toPlane w‖ + 1) / ((N : ℝ) + 1) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hN0 (by positivity)]
      push_cast
      nlinarith [norm_nonneg (toPlane w), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h5 : Metric.infDist (unitDir z) U < 1 / (((N + j + 1 + m : ℕ) + 1 : ℕ) : ℝ) := hz2
    calc Metric.infDist (unitDir (z + w)) U
        ≤ Metric.infDist (unitDir z) U + ‖unitDir (z + w) - unitDir z‖ := h2
      _ < 1 / ((N : ℝ) + 1) + 2 * ‖toPlane w‖ / ((N : ℝ) + 1) := by
          have := hdist.trans h1
          linarith
      _ = (2 * ‖toPlane w‖ + 1) / ((N : ℝ) + 1) := by ring
      _ ≤ 1 / ((j + 1 : ℕ) : ℝ) := h4

/-- The image of the terminal filter under a lattice translation is at most the terminal filter. -/
theorem termFilterAux_map_add_le (U : Set Plane) (w : ℤ × ℤ) :
    Filter.map (fun z : ℤ × ℤ => z + w) (terminalFilter U) ≤ terminalFilter U := by
  intro s hs
  obtain ⟨j, hj⟩ := mem_terminalFilter_iff.1 hs
  obtain ⟨j', hj'⟩ := termFilterAux_exists_shift U w j
  rw [Filter.mem_map]
  exact mem_terminalFilter_iff.2 ⟨j', fun z hz => hj (hj' z hz)⟩

/-- Translation invariance of the terminal filter. -/
theorem termFilterAux_map_add_eq (U : Set Plane) (w : ℤ × ℤ) :
    Filter.map (fun z : ℤ × ℤ => z + w) (terminalFilter U) = terminalFilter U := by
  refine le_antisymm (termFilterAux_map_add_le U w) ?_
  have h := Filter.map_mono (m := fun z : ℤ × ℤ => z + w) (termFilterAux_map_add_le U (-w))
  rwa [Filter.map_map, show ((fun z : ℤ × ℤ => z + w) ∘ fun z : ℤ × ℤ => z + -w) = id by
    funext z; simp, Filter.map_id] at h

/-- The terminal filter escapes every finite set. -/
theorem termFilterAux_le_cofinite (U : Set Plane) : terminalFilter U ≤ cofinite := by
  intro s hs
  have hfin : sᶜ.Finite := hs
  obtain ⟨B, hB⟩ := (hfin.image fun z : ℤ × ℤ => max |z.1| |z.2|).bddAbove
  refine mem_terminalFilter_iff.2 ⟨B.toNat, fun z hz => ?_⟩
  by_contra hzs
  have h1 : max |z.1| |z.2| ≤ B := hB ⟨z, hzs, rfl⟩
  have h2 : ((B.toNat + 1 : ℕ) : ℤ) < max |z.1| |z.2| := by exact_mod_cast hz.1
  have h3 : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
  push_cast at h2
  omega

/-- Every tail of the terminal filter of a nonempty set of unit directions contains a lattice point. -/
theorem termFilterAux_tail_nonempty (U : Set Plane) {u : Plane} (hu : u ∈ U) (hu1 : ‖u‖ = 1)
    (j : ℕ) : (terminalTail U (j + 1)).Nonempty := by
  set R : ℝ := 4 * ((j : ℝ) + 1) + 4 with hR
  have hRpos : 0 < R := by positivity
  set z : ℤ × ℤ := (round (R * u 0), round (R * u 1)) with hz
  set e : Plane := toPlane z - R • u with he
  have he0 : e 0 = (round (R * u 0) : ℝ) - R * u 0 := by
    simp [he, termFilterAux_toPlane_zero, hz]
  have he1 : e 1 = (round (R * u 1) : ℝ) - R * u 1 := by
    simp [he, termFilterAux_toPlane_one, hz]
  have hen : ‖e‖ ≤ 1 := by
    refine (termFilterAux_norm_le e).trans ?_
    rw [he0, he1]
    have a0 := abs_sub_round (R * u 0)
    have a1 := abs_sub_round (R * u 1)
    rw [abs_sub_comm] at a0 a1
    linarith
  have hRu : ‖R • u‖ = R := by
    rw [norm_smul, hu1, Real.norm_eq_abs, abs_of_pos hRpos, mul_one]
  have hz_ge : R - 1 ≤ ‖toPlane z‖ := by
    have h3 : ‖R • u‖ - ‖toPlane z‖ ≤ ‖R • u - toPlane z‖ := norm_sub_norm_le _ _
    rw [hRu, norm_sub_rev] at h3
    have h4 : ‖toPlane z - R • u‖ ≤ 1 := hen
    linarith
  have hmaxR : (R - 1) / 2 ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    have := termFilterAux_norm_le_two_max z
    linarith
  refine ⟨z, ?_, ?_⟩
  · have h1 : ((j + 1 : ℕ) : ℝ) < max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have h2 : (((j + 1 : ℕ) : ℤ) : ℝ) < ((max |z.1| |z.2| : ℤ) : ℝ) := by
      rw [Int.cast_max, Int.cast_abs, Int.cast_abs]
      simpa using h1
    exact_mod_cast h2
  · have hne : R • u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hRu
      linarith
    have hb := excessAux_norm_unitDir_sub_le (a := toPlane z) hne
    have hsub : toPlane z - R • u = e := rfl
    rw [hsub, hRu] at hb
    have hunit : R⁻¹ • (R • u) = u := by
      rw [smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
    rw [hunit] at hb
    have hd : Metric.infDist (unitDir z) U ≤ dist (unitDir z) u := Metric.infDist_le_dist_of_mem hu
    rw [dist_eq_norm] at hd
    have hb' : 2 * ‖e‖ / R ≤ 2 / R :=
      div_le_div_of_nonneg_right (by linarith) hRpos.le
    have hlt : 2 / R < 1 / (((j + 1 : ℕ) : ℝ)) := by
      rw [div_lt_div_iff₀ hRpos (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [hR]
      nlinarith
    exact lt_of_le_of_lt (hd.trans (hb.trans hb')) hlt

end AhlbergHoffman.A2.Prescribed
