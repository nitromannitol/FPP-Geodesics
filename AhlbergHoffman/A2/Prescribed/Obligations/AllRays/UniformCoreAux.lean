/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Rayb.Cocycle

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Euclidean control of a lattice box. -/
theorem uniformCore_norm_le {A N : ℕ} {y : ℤ × ℤ}
    (hy : max |y.1| |y.2| ≤ (A * N : ℕ)) :
    ‖toPlane y‖ ≤ 2 * (A : ℝ) * N := by
  have h1 : |(y.1 : ℝ)| ≤ (A : ℝ) * N := by
    exact_mod_cast (le_max_left |y.1| |y.2|).trans hy
  have h2 : |(y.2 : ℝ)| ≤ (A : ℝ) * N := by
    exact_mod_cast (le_max_right |y.1| |y.2|).trans hy
  exact (R418.norm_toPlane_le_abs_add_abs y).trans (by linarith)

/-- A spatial asymptote controls both endpoints uniformly in a growing box. -/
theorem uniformCore_box {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} {q : Plane →L[ℝ] ℝ}
    (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y => |B 0 y - q (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ y z : ℤ × ℤ,
      max |y.1| |y.2| ≤ (A * N : ℕ) → max |z.1| |z.2| ≤ (A * N : ℕ) →
      |B y z - q (toPlane z - toPlane y)| ≤ ε * N := by
  obtain ⟨K, hK, hbound⟩ := R418.exists_bound_of_tendsto hlin
    (show 0 < ε / (8 * (A + 1 : ℝ)) by positivity)
  have hlarge : ∀ᶠ N : ℕ in atTop, 4 * K / ε ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with N hN y z hy hz
  have ey := hbound y
  have ez := hbound z
  have ny := uniformCore_norm_le hy
  have nz := uniformCore_norm_le hz
  have hδ : 0 ≤ ε / (8 * (A + 1 : ℝ)) := by positivity
  have ep : ε / (8 * (A + 1 : ℝ)) * (4 * (A : ℝ)) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (A + 1 : ℝ))]
    nlinarith
  have hKN : 4 * K ≤ ε * N := by simpa [mul_comm] using (div_le_iff₀ hε).1 hN
  have heq : B y z - q (toPlane z - toPlane y) =
      (B 0 z - q (toPlane z)) - (B 0 y - q (toPlane y)) := by
    rw [map_sub, R418.isBusemann_add hB 0 y z]
    ring
  rw [heq]
  calc
    _ ≤ |B 0 z - q (toPlane z)| + |B 0 y - q (toPlane y)| := abs_sub _ _
    _ ≤ ε / (8 * (A + 1 : ℝ)) * (4 * (A : ℝ) * N) + 2 * K := by
      have hny := mul_le_mul_of_nonneg_left ny hδ
      have hnz := mul_le_mul_of_nonneg_left nz hδ
      nlinarith only [ey, ez, hny, hnz]
    _ ≤ ε * N := by
      have := mul_le_mul_of_nonneg_right ep (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      nlinarith only [this, hKN]

/-- The normalized value of a fixed linear field along moving endpoints. -/
theorem uniformCore_limit {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} {q : Plane →L[ℝ] ℝ}
    (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y => |B 0 y - q (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (A : ℕ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hpos : ∀ k, 0 < N k) (y z : ℕ → ℤ × ℤ)
    (hy : ∀ k, max |(y k).1| |(y k).2| ≤ (A * N k : ℕ))
    (hz : ∀ k, max |(z k).1| |(z k).2| ≤ (A * N k : ℕ))
    (v : Plane)
    (hv : Tendsto (fun k => (N k : ℝ)⁻¹ • (toPlane (z k) - toPlane (y k))) atTop (𝓝 v)) :
    Tendsto (fun k => B (y k) (z k) / N k) atTop (𝓝 (q v)) := by
  have herr : Tendsto
      (fun k => (B (y k) (z k) - q (toPlane (z k) - toPlane (y k))) / N k)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hN.eventually (uniformCore_box hB hlin A (half_pos hε))] with k hk
    have hn : (0 : ℝ) < N k := by exact_mod_cast hpos k
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn]
    exact ((div_le_iff₀ hn).2 (hk (y k) (z k) (hy k) (hz k))).trans_lt (half_lt_self hε)
  have hq := q.continuous.tendsto v |>.comp hv
  have heq : ∀ k, (B (y k) (z k) - q (toPlane (z k) - toPlane (y k))) / N k +
      q ((N k : ℝ)⁻¹ • (toPlane (z k) - toPlane (y k))) = B (y k) (z k) / N k := by
    intro k
    simp only [map_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  simpa only [zero_add] using (herr.add hq).congr heq

/-- A violation can be oriented to have positive error. -/
theorem uniformCore_orient {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (q : Plane →L[ℝ] ℝ) (A N : ℕ) (ε : ℝ) (y z : ℤ × ℤ)
    (hy : max |y.1| |y.2| ≤ (A * N : ℕ))
    (hz : max |z.1| |z.2| ≤ (A * N : ℕ))
    (hbad : ε * N < |B y z - q (toPlane z - toPlane y)|) :
    ∃ y z : ℤ × ℤ, max |y.1| |y.2| ≤ (A * N : ℕ) ∧
      max |z.1| |z.2| ≤ (A * N : ℕ) ∧
      ε * N < B y z - q (toPlane z - toPlane y) := by
  rcases lt_abs.1 hbad with h | h
  · exact ⟨y, z, hy, hz, h⟩
  · refine ⟨z, y, hz, hy, ?_⟩
    have haa := R418.isBusemann_add hB y y y
    have hab := R418.isBusemann_add hB y z y
    have hq : q (toPlane y - toPlane z) = -q (toPlane z - toPlane y) := by
      rw [← map_neg, neg_sub]
    rw [hq]
    linarith

end AhlbergHoffman.A2.Prescribed
