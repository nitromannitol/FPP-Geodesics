/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Edge
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Statements.PlaneNorm

/-!
# Geometric helpers for the divergence of the additive excess

Deterministic geometry for `excess_diverges` (Part III, Section 4.4, `eq:excess-diverges`).

* `excessBox c n`, `excessEdges S`: the sites of the box `c + K_{2n}` and the bonds inside a finite
  set of sites (`mem_excessBox`, `mem_excessEdges`);
* `excessAux_norm_toPlane_sub_le_of_mem_box`: a site of the box centred at `w - n e₁` is within `5 n`
  of `w`;
* `excessAux_exists_scale`: a single scale `J` beyond which a pair at distance `≥ J` from `w` with the
  direction of `z - w` within `1 / (J + 1)` of `u` is outside the box and satisfies the same
  hypotheses with respect to the origin, at any prescribed earlier scale.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem excessAux_toPlane_sub (a b : ℤ × ℤ) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The sites `v` with `max |v.1 - c.1| |v.2 - c.2| ≤ 2 n`: the box `c + K_{2n}`. -/
@[expose] def excessBox (c : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - 2 * (n : ℤ)) (c.1 + 2 * (n : ℤ)) ×ˢ Finset.Icc (c.2 - 2 * (n : ℤ)) (c.2 + 2 * (n : ℤ))

theorem mem_excessBox {c v : ℤ × ℤ} {n : ℕ} :
    v ∈ excessBox c n ↔ max |(v - c).1| |(v - c).2| ≤ 2 * (n : ℤ) := by
  simp only [excessBox, Finset.mem_product, Finset.mem_Icc, max_le_iff, abs_le, Prod.fst_sub,
    Prod.snd_sub]
  omega

open Classical in
/-- The bonds with both endpoints in `S`. -/
@[expose] noncomputable def excessEdges (S : Finset (ℤ × ℤ)) : Finset Edge :=
  S.sym2.subtype (· ∈ grid.edgeSet)

theorem mem_excessEdges {S : Finset (ℤ × ℤ)} {f : Edge} :
    f ∈ excessEdges S ↔ ∀ v ∈ (f : Sym2 (ℤ × ℤ)), v ∈ S := by
  classical
  simp only [excessEdges, Finset.mem_subtype, Finset.mem_sym2_iff]

theorem excessAux_norm_toPlane_le (v : ℤ × ℤ) : ‖toPlane v‖ ≤ |(v.1 : ℝ)| + |(v.2 : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [toPlane, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (v.1 : ℝ), abs_nonneg (v.2 : ℝ), sq_abs (v.1 : ℝ), sq_abs (v.2 : ℝ)]

/-- A site of the box centred at `w - n e₁` is within `5 n` of `w`. -/
theorem excessAux_norm_toPlane_sub_le_of_mem_box {w v : ℤ × ℤ} {n : ℕ}
    (hv : v ∈ excessBox (w - ((n : ℤ), 0)) n) : ‖toPlane (v - w)‖ ≤ 5 * n := by
  rw [mem_excessBox] at hv
  have h1 : |(v - w).1| ≤ 3 * (n : ℤ) := by
    simp only [max_le_iff, abs_le, Prod.fst_sub, Prod.snd_sub] at hv ⊢
    omega
  have h2 : |(v - w).2| ≤ 2 * (n : ℤ) := by
    simp only [max_le_iff, abs_le, Prod.fst_sub, Prod.snd_sub] at hv ⊢
    omega
  refine (excessAux_norm_toPlane_le _).trans ?_
  have h1' : |((v - w).1 : ℝ)| ≤ 3 * n := by
    rw [← Int.cast_abs]; exact_mod_cast h1
  have h2' : |((v - w).2 : ℝ)| ≤ 2 * n := by
    rw [← Int.cast_abs]; exact_mod_cast h2
  linarith

/-- Normalising two vectors that differ by `a - b` moves them by at most `2 ‖a - b‖ / ‖b‖`. -/
theorem excessAux_norm_unitDir_sub_le {a b : Plane} (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv,
      norm_norm]
    rw [inv_mul_cancel₀ hb'.ne', le_div_iff₀ hb']
    linarith
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by
    rw [inv_sub_inv ha'.ne' hb'.ne', abs_div, abs_of_pos (mul_pos ha' hb')]
    field_simp
  rw [h1]
  have h2 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  rw [inv_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right hb']
  linarith

/-- Translating the base point by `w` moves the direction of a far site by `2 ‖w‖ / ‖z - w‖`. -/
theorem excessAux_norm_unitDir_sub_unitDir_sub_le (w z : ℤ × ℤ) (hz : 0 < ‖toPlane (z - w)‖) :
    ‖unitDir z - unitDir (z - w)‖ ≤ 2 * ‖toPlane w‖ / ‖toPlane (z - w)‖ := by
  have hne : toPlane (z - w) ≠ 0 := norm_pos_iff.1 hz
  have h := excessAux_norm_unitDir_sub_le (a := toPlane z) hne
  rw [excessAux_toPlane_sub] at h
  rw [sub_sub_cancel] at h
  unfold unitDir
  rw [excessAux_toPlane_sub]
  exact h

/-- **One scale for the shifted pair.** Given the box radius `n` and an earlier scale `j₀`, there is a
scale `J` such that any pair `x, z` with both at distance `≥ J` from `w` and the direction of `z - w`
within `1 / (J + 1)` of `u` has `z` outside the box centred at `w - n e₁`, both at distance `≥ j₀` from
the origin, and the direction of `z` within `1 / (j₀ + 1)` of `u`. -/
theorem excessAux_exists_scale (w : ℤ × ℤ) (n j₀ : ℕ) (u : Plane) :
    ∃ J : ℕ, ∀ x z : ℤ × ℤ, (J : ℝ) ≤ ‖toPlane (x - w)‖ → (J : ℝ) ≤ ‖toPlane (z - w)‖ →
      ‖unitDir (z - w) - u‖ < 1 / ((J : ℝ) + 1) →
        z ∉ excessBox (w - ((n : ℤ), 0)) n ∧ (j₀ : ℝ) ≤ ‖toPlane x‖ ∧ (j₀ : ℝ) ≤ ‖toPlane z‖ ∧
          ‖unitDir z - u‖ < 1 / ((j₀ : ℝ) + 1) := by
  set a : ℝ := ‖toPlane w‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  obtain ⟨J, hJ⟩ := exists_nat_ge (5 * (n : ℝ) + 1 + ((j₀ : ℝ) + a) + (2 * (j₀ : ℝ) + 2) +
    4 * a * ((j₀ : ℝ) + 1))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj0 : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg j₀
  have hmul : 0 ≤ 4 * a * ((j₀ : ℝ) + 1) := by positivity
  have hJpos : (0 : ℝ) < J := by linarith
  refine ⟨J, ?_⟩
  intro x z hx hz hdir
  have hzpos : 0 < ‖toPlane (z - w)‖ := lt_of_lt_of_le hJpos hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    have := excessAux_norm_toPlane_sub_le_of_mem_box hmem
    linarith
  · have h1 : ‖toPlane (x - w)‖ ≤ ‖toPlane x‖ + a := by
      rw [excessAux_toPlane_sub]
      exact norm_sub_le _ _
    linarith
  · have h1 : ‖toPlane (z - w)‖ ≤ ‖toPlane z‖ + a := by
      rw [excessAux_toPlane_sub]
      exact norm_sub_le _ _
    linarith
  · have hs := excessAux_norm_unitDir_sub_unitDir_sub_le w z hzpos
    have hq : 2 * a / ‖toPlane (z - w)‖ ≤ 2 * a / (J : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hJpos hz
    have hq2 : 2 * a / (J : ℝ) ≤ 1 / (2 * ((j₀ : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hJpos (by positivity)]
      nlinarith
    have hr : 1 / ((J : ℝ) + 1) < 1 / (2 * ((j₀ : ℝ) + 1)) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    have htri : ‖unitDir z - u‖ ≤ ‖unitDir z - unitDir (z - w)‖ + ‖unitDir (z - w) - u‖ := by
      have := norm_add_le (unitDir z - unitDir (z - w)) (unitDir (z - w) - u)
      simpa using this
    have hhalf : 1 / (2 * ((j₀ : ℝ) + 1)) + 1 / (2 * ((j₀ : ℝ) + 1)) = 1 / ((j₀ : ℝ) + 1) := by
      field_simp
      ring
    linarith

end AhlbergHoffman.A2.Prescribed
