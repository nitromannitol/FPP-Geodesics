/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.R413.Corner
public import AhlbergHoffman.R413.Chunk.Path

/-!
# Pointwise bounds for the mean norm excess of the end vectors

Source: Part I, Section 3 (the mean norm excess `μ(V) - F(V)`).

For a lattice vector `V` with `x(V) = V.1 ≥ 0` and `r(V) = rc b V`, the excess `μ(V) - F(V)` satisfies

* the linear bound `μ(V) - F(V) ≤ (μ(e₂) + |a|) |r(V)|` (`excess_le_linear`);
* the one-sided bound `μ(V) - F(V) ≤ ε σ r(V)` for `0 ≤ σ r(V) ≤ δ x(V)` (`excess_le_of_slope`), from the one-sided
  estimate `R413.sub_suppFun_le_of_slope`;

and the vectors of the strip number `l` satisfy `|r(V) - σ M s| ≤ (l (2R + 5) + R + 1) s` (`abs_sub_le_of_strip`).
-/

@[expose] public section

open AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace AhlbergHoffman.Ordinary.NormExcessAux

theorem toPlane_zero (V : ℤ × ℤ) : AhlbergHoffman.toPlane V 0 = V.1 := by
  simp [AhlbergHoffman.toPlane]

theorem toPlane_one (V : ℤ × ℤ) : AhlbergHoffman.toPlane V 1 = V.2 := by
  simp [AhlbergHoffman.toPlane]

/-- A lattice vector is `x(V) u + r(V) e₂`. -/
theorem toPlane_eq (b : ℝ) (V : ℤ × ℤ) :
    AhlbergHoffman.toPlane V = (V.1 : ℝ) • R413.dirVec b + R413.rc b V • e1 := by
  have h := R413.decomp_dirVec b (AhlbergHoffman.toPlane V)
  rw [toPlane_zero, toPlane_one] at h
  exact h

theorem toPlane_rc (b : ℝ) (V : ℤ × ℤ) :
    AhlbergHoffman.toPlane V 1 - b * AhlbergHoffman.toPlane V 0 = R413.rc b V := by
  rw [toPlane_zero, toPlane_one]
  rfl

/-- The lattice functional `linZ` is the functional `suppFun` on the plane. -/
theorem linZ_eq (μ : Seminorm ℝ ℝ²) (b a : ℝ) (V : ℤ × ℤ) :
    R413.linZ (μ (R413.dirVec b)) a b V = R413.suppFun μ b a (AhlbergHoffman.toPlane V) := by
  rw [R413.suppFun_apply, toPlane_zero, toPlane_one]
  rfl

/-- **The linear bound** (Part I, Section 3): `μ(V) - F(V) ≤ (μ(e₂) + |a|) |r(V)|` for `x(V) ≥ 0`. -/
theorem excess_le_linear (μ : Seminorm ℝ ℝ²) (b a : ℝ) {V : ℤ × ℤ} (hV : 0 ≤ V.1) :
    μ (AhlbergHoffman.toPlane V) - R413.linZ (μ (R413.dirVec b)) a b V ≤
      (μ e1 + |a|) * |R413.rc b V| := by
  have hV' : (0 : ℝ) ≤ V.1 := by exact_mod_cast hV
  have h1 : μ (AhlbergHoffman.toPlane V) ≤ V.1 * μ (R413.dirVec b) + |R413.rc b V| * μ e1 := by
    rw [toPlane_eq b V]
    calc μ ((V.1 : ℝ) • R413.dirVec b + R413.rc b V • e1)
        ≤ μ ((V.1 : ℝ) • R413.dirVec b) + μ (R413.rc b V • e1) := map_add_le_add _ _ _
      _ = V.1 * μ (R413.dirVec b) + |R413.rc b V| * μ e1 := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hV', Real.norm_eq_abs]
  have h2 : -(|a| * |R413.rc b V|) ≤ a * R413.rc b V := by
    have := neg_abs_le (a * R413.rc b V)
    rwa [abs_mul] at this
  have h3 : R413.linZ (μ (R413.dirVec b)) a b V = μ (R413.dirVec b) * V.1 + a * R413.rc b V := rfl
  rw [h3]
  nlinarith

/-- **The one-sided bound** (Part I, Section 3): if the estimate `R413.sub_suppFun_le_of_slope` holds with constants
`ε, δ`, then `μ(V) - F(V) ≤ ε σ r(V)` whenever `x(V) > 0` and `0 ≤ σ r(V) ≤ δ x(V)`. -/
theorem excess_le_of_slope (μ : Seminorm ℝ ℝ²) (b a σ : ℝ)
    (hσ : (σ = 1 ∧ a = R413.aRight μ b) ∨ (σ = -1 ∧ a = R413.aLeft μ b)) {ε δ : ℝ}
    (hδ : ∀ q : ℝ², 0 < q 0 →
      (0 < q 1 - b * q 0 → q 1 - b * q 0 ≤ δ * q 0 →
        μ q - R413.suppFun μ b (R413.aRight μ b) q ≤ ε * (q 1 - b * q 0)) ∧
      (q 1 - b * q 0 < 0 → -(q 1 - b * q 0) ≤ δ * q 0 →
        μ q - R413.suppFun μ b (R413.aLeft μ b) q ≤ ε * (-(q 1 - b * q 0))))
    {V : ℤ × ℤ} (hV : 0 < V.1) (h0 : 0 ≤ σ * R413.rc b V) (hδV : σ * R413.rc b V ≤ δ * V.1) :
    μ (AhlbergHoffman.toPlane V) - R413.linZ (μ (R413.dirVec b)) a b V ≤
      ε * (σ * R413.rc b V) := by
  have hq0 : 0 < AhlbergHoffman.toPlane V 0 := by
    rw [toPlane_zero]; exact Int.cast_pos.2 hV
  have hV' : (0 : ℝ) ≤ V.1 := Int.cast_nonneg hV.le
  rw [linZ_eq]
  by_cases hr : R413.rc b V = 0
  · have h3 : μ (AhlbergHoffman.toPlane V) = V.1 * μ (R413.dirVec b) := by
      rw [toPlane_eq b V, hr, zero_smul, add_zero, map_smul_eq_mul, Real.norm_of_nonneg hV']
    have h4 : R413.suppFun μ b a (AhlbergHoffman.toPlane V) = μ (R413.dirVec b) * V.1 := by
      rw [R413.suppFun_apply, toPlane_rc b V, hr, toPlane_zero]
      ring
    rw [h3, h4, hr]
    ring_nf
    exact le_rfl
  · obtain ⟨hσ1, rfl⟩ | ⟨hσ1, rfl⟩ := hσ
    · subst hσ1
      have hr0 : 0 < R413.rc b V := lt_of_le_of_ne (by linarith) (Ne.symm hr)
      have := (hδ _ hq0).1 (by rwa [toPlane_rc b V]) (by
        rw [toPlane_rc b V, toPlane_zero]; linarith)
      rw [toPlane_rc b V] at this
      linarith
    · subst hσ1
      have hr0 : R413.rc b V < 0 := lt_of_le_of_ne (by linarith) hr
      have := (hδ _ hq0).2 (by rwa [toPlane_rc b V]) (by
        rw [toPlane_rc b V, toPlane_zero]; linarith)
      rw [toPlane_rc b V] at this
      linarith

/-- The vectors of the strip number `l` (either sign) satisfy `|r - σ M s| ≤ (l (2R + 5) + R + 1) s` for `s ≥ 1`
(the strip height `⌈(2R + 4) s⌉` is at most `(2R + 5) s`). -/
theorem abs_sub_le_of_strip {R : ℝ} (hR : 0 < R) {s : ℕ} (hs : 1 ≤ s) {σ : ℝ} (M l : ℕ) {r : ℝ}
    (h : |r - (σ * M * s + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1 ∨
      |r - (σ * M * s - ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1) :
    |r - σ * M * s| ≤ (l * (2 * R + 5) + R + 1) * s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hceil : (⌈(2 * R + 4) * s⌉₊ : ℝ) ≤ (2 * R + 5) * s := by
    have := Nat.ceil_lt_add_one (a := (2 * R + 4) * (s : ℝ)) (by positivity)
    nlinarith
  have hH : (((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ)) ≤ l * ((2 * R + 5) * s) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg l)
  have hH0 : (0 : ℝ) ≤ ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases h with h | h
  · rw [abs_le] at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  · rw [abs_le] at h ⊢
    constructor <;> nlinarith [h.1, h.2]

end AhlbergHoffman.Ordinary.NormExcessAux
