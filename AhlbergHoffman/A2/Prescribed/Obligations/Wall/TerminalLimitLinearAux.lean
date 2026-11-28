/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helpers for the linear asymptote of limits of terminal differences

Deterministic core of `ae_field_linear_of_terminals` (Part II, Section 3.2). Fix a sample and
a continuous linear form `r`, and assume the cofinal bounds in the form: along every scale `R_j → ∞`,
sites `y_j` with `y_j / R_j → v`, and terminals `z_j` with `|z_j| / R_j → ∞` and direction tending to `u`,
the normalized differences `(T(0, z_j) - T(y_j, z_j)) / R_j` tend to `r(v)`.

* `terminalAux_toPlane_zero`: the lattice point `0` is the origin of the plane;
* `terminalAux_norm_unitDir`: `unitDir` of a nonzero lattice point has norm one;
* `terminalAux_field_linear`: if `ε ≤ |b(0, y) - r(y)| / |y|` for infinitely many `y`, then the cofinal
  bounds fail along a suitable choice of scales, sites and terminals (compactness of the unit sphere,
  diagonal choice of terminals).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem terminalAux_toPlane_zero : toPlane (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem terminalAux_norm_unitDir {z : ℤ × ℤ} (hz : ‖toPlane z‖ ≠ 0) : ‖unitDir z‖ = 1 := by
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]

/-- Numerical core of the contradiction: if `Δ / R` is within `ε / 4` of `r(v)`, the pair error
`|Δ - B|` is below one, `R ≥ 4 / ε`, and `r(w)` is within `ε / 4` of `r(v)`, then
`|B - R r(w)| < ε R`. -/
theorem terminalAux_numeric {ε R B Δ rv rw : ℝ} (hε : 0 < ε) (hR : 4 / ε ≤ R)
    (h1 : |Δ - B| < 1) (h2 : |Δ / R - rv| ≤ ε / 4) (h3 : |rv - rw| < ε / 4) :
    |B - R * rw| < ε * R := by
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hR' : 4 ≤ ε * R := by
    have := mul_le_mul_of_nonneg_left hR hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have e1 : |Δ - R * rv| ≤ R * (ε / 4) := by
    have : Δ - R * rv = R * (Δ / R - rv) := by field_simp
    rw [this, abs_mul, abs_of_pos hRpos]
    exact mul_le_mul_of_nonneg_left h2 hRpos.le
  have e2 : |R * rv - R * rw| ≤ R * (ε / 4) := by
    rw [← mul_sub, abs_mul, abs_of_pos hRpos]
    exact mul_le_mul_of_nonneg_left h3.le hRpos.le
  have e3 : |B - R * rw| ≤ |B - Δ| + |Δ - R * rv| + |R * rv - R * rw| := by
    calc |B - R * rw| = |(B - Δ) + (Δ - R * rv) + (R * rv - R * rw)| := by ring_nf
      _ ≤ |(B - Δ) + (Δ - R * rv)| + |R * rv - R * rw| := abs_add_le _ _
      _ ≤ |B - Δ| + |Δ - R * rv| + |R * rv - R * rw| := by
        gcongr; exact abs_add_le _ _
  rw [abs_sub_comm B Δ] at e3
  nlinarith

/-- **Deterministic core.** If the cofinal bounds hold for `ω` in the form `hcof` (with limit `r v`), then
the field `b`, a limit of differences to terminals `z_n` with `|z_n| → ∞` and direction tending to `u`, satisfies
`|b(0, y) - r(y)| = o(|y|)`. -/
theorem terminalAux_field_linear (ω : Config) (u : Plane) (r : Plane →L[ℝ] ℝ)
    (hcof : ∀ (v : Plane) (R : ℕ → ℝ) (y z : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • toPlane (y n)) atTop (𝓝 v) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        |((passageTime ω 0 (z n) : ℝ) - passageTime ω (y n) (z n)) / R n - r v| ≤ ε)
    (z : ℕ → ℤ × ℤ) (hz : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) (b : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hb : ∀ x y : ℤ × ℤ, Tendsto (fun n => (passageTime ω x (z n) : ℝ) - passageTime ω y (z n))
      atTop (𝓝 (b x y))) :
    Tendsto (fun y : ℤ × ℤ => |b 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  rw [eventually_cofinite] at hcon
  have hS : {y : ℤ × ℤ | ¬ dist (|b 0 y - r (toPlane y)| / ‖toPlane y‖) 0 < ε}.Infinite := hcon
  -- an injective sequence of bad sites
  let e := hS.natEmbedding _
  set y : ℕ → ℤ × ℤ := fun j => (e j).1 with hy
  have hyinj : Function.Injective y := Subtype.val_injective.comp e.injective
  have hyS : ∀ j, ε ≤ |b 0 (y j) - r (toPlane (y j))| / ‖toPlane (y j)‖ := by
    intro j
    have := (e j).2
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_abs, abs_norm, not_lt] at this
    exact this
  have hynz : ∀ j, ‖toPlane (y j)‖ ≠ 0 := by
    intro j h0
    have := hyS j
    rw [h0, div_zero] at this
    exact absurd this (not_le.2 hε)
  have hRpos : ∀ j, 0 < ‖toPlane (y j)‖ := fun j => lt_of_le_of_ne (norm_nonneg _) (hynz j).symm
  -- compactness of the unit sphere
  obtain ⟨v, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq
    (x := fun j => unitDir (y j))
    (fun j => by rw [mem_sphere_zero_iff_norm]; exact terminalAux_norm_unitDir (hynz j))
  set y' : ℕ → ℤ × ℤ := fun j => y (φ j) with hy'
  set R : ℕ → ℝ := fun j => ‖toPlane (y' j)‖ with hRdef
  have hR : Tendsto R atTop atTop := by
    have h1 : Tendsto y' atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hyinj.comp hφ.injective).tendsto_cofinite
    exact Shape.tendsto_norm_toPlane_cofinite.comp h1
  have hR0 : ∀ j, 0 < R j := fun j => hRpos (φ j)
  -- diagonal choice of the terminals
  have hex : ∀ j : ℕ, ∃ n : ℕ, R j ^ 2 ≤ ‖toPlane (z n)‖ ∧
      dist (unitDir (z n)) u < 1 / ((j : ℝ) + 1) ∧
      dist ((passageTime ω 0 (z n) : ℝ) - passageTime ω (y' j) (z n)) (b 0 (y' j)) < 1 := by
    intro j
    have h1 := (tendsto_atTop.1 hz) (R j ^ 2)
    have h2 := (Metric.tendsto_nhds.1 hzu) (1 / ((j : ℝ) + 1)) (by positivity)
    have h3 := (Metric.tendsto_nhds.1 (hb 0 (y' j))) 1 one_pos
    exact (h1.and (h2.and h3)).exists
  choose n hn using hex
  set z' : ℕ → ℤ × ℤ := fun j => z (n j) with hz'
  have hz'R : Tendsto (fun j => ‖toPlane (z' j)‖ / R j) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) hR
    rw [le_div_iff₀ (hR0 j)]
    have := (hn j).1
    nlinarith
  have hz'u : Tendsto (fun j => unitDir (z' j)) atTop (𝓝 u) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    exact squeeze_zero (fun j => dist_nonneg) (fun j => (hn j).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun j => (R j)⁻¹ • toPlane (y' j)) atTop (𝓝 v) := hlim
  have hmain := hcof v R y' z' hR hz'R hz'u hv (ε / 4) (by positivity)
  have hrv : Tendsto (fun j => r (unitDir (y' j))) atTop (𝓝 (r v)) :=
    (r.continuous.tendsto v).comp hlim
  have h3 := (Metric.tendsto_nhds.1 hrv) (ε / 4) (by positivity)
  obtain ⟨j, hj1, hj2, hj3⟩ := (hmain.and (h3.and (hR.eventually_ge_atTop (4 / ε)))).exists
  have hnum := terminalAux_numeric (B := b 0 (y' j)) (rw := r (unitDir (y' j)))
    hε hj3 (by have h := (hn j).2.2; rwa [Real.dist_eq] at h) hj1
    (by rw [abs_sub_comm]; simpa [Real.dist_eq] using hj2)
  have hsm : toPlane (y' j) = R j • unitDir (y' j) := by
    rw [hRdef, unitDir]
    simp only
    rw [smul_inv_smul₀ (hynz (φ j))]
  have hbad := hyS (φ j)
  rw [le_div_iff₀ (hR0 j)] at hbad
  have : r (toPlane (y' j)) = R j * r (unitDir (y' j)) := by
    rw [hsm, map_smul, smul_eq_mul]
  rw [this] at hbad
  linarith

end AhlbergHoffman.A2.Prescribed
