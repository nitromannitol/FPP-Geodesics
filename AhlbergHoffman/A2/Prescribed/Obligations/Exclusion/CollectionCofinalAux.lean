/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Collection.LateDifferences
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir

/-!
# Helpers for the cofinal bounds of a collection

Part III, Section 4.2. Three independent pieces, used by
`AhlbergHoffman.A2.Prescribed.ae_collection_cofinal_bounds`:

* a terminal on a tail of the terminal filter, far from the origin and close to the set `U` of directions,
  at which the ordinary differences at a fixed pair are the Busemann differences of the end
  (`collectionCofinal_exists_terminal`);
* a convergent subsequence of the directions of such terminals (`collectionCofinal_subseq_limit`);
* the ratio of the norms of the terminals to the scales tends to infinity (`collectionCofinal_ratio_tendsto`).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The first coordinate of a lattice point is bounded by the norm of the corresponding point of the plane. -/
theorem collectionCofinal_abs_fst_le (z : ℤ × ℤ) : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
  have h := PiLp.norm_apply_le (toPlane z) 0
  simpa [toPlane] using h

/-- The second coordinate of a lattice point is bounded by the norm of the corresponding point of the plane. -/
theorem collectionCofinal_abs_snd_le (z : ℤ × ℤ) : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
  have h := PiLp.norm_apply_le (toPlane z) 1
  simpa [toPlane] using h

/-- A terminal in the tail `j` has norm larger than `j`. -/
theorem collectionCofinal_lt_norm_of_mem_tail {U : Set Plane} {j : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ terminalTail U j) : (j : ℝ) < ‖toPlane z‖ := by
  have h1 : ((j : ℤ) : ℝ) < ((max |z.1| |z.2| : ℤ) : ℝ) := by exact_mod_cast hz.1
  push_cast at h1
  rcases le_total |(z.1 : ℝ)| |(z.2 : ℝ)| with h | h
  · rw [max_eq_right h] at h1
    exact lt_of_lt_of_le h1 (collectionCofinal_abs_snd_le z)
  · rw [max_eq_left h] at h1
    exact lt_of_lt_of_le h1 (collectionCofinal_abs_fst_le z)

/-- Along a sequence of terminals tending to `U`, eventually the norms are larger than any given bound. -/
theorem collectionCofinal_eventually_norm {U : Set Plane} {z : ℕ → ℤ × ℤ}
    (hz : Tendsto z atTop (terminalFilter U)) (M : ℝ) : ∀ᶠ k in atTop, M ≤ ‖toPlane (z k)‖ := by
  have h := ((terminalFilter_hasBasis U).tendsto_right_iff.1 hz) (⌈M⌉₊) trivial
  filter_upwards [h] with k hk
  have h1 := collectionCofinal_lt_norm_of_mem_tail hk
  have h2 : M ≤ ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil M]
  linarith

/-- Along a sequence of terminals tending to `U`, eventually the directions are within `δ` of `U`. -/
theorem collectionCofinal_eventually_infDist {U : Set Plane} {z : ℕ → ℤ × ℤ}
    (hz : Tendsto z atTop (terminalFilter U)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, Metric.infDist (unitDir (z k)) U < δ := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  have h := ((terminalFilter_hasBasis U).tendsto_right_iff.1 hz) j trivial
  filter_upwards [h] with k hk
  have h1 := hk.2
  have h2 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) + 1) := by push_cast; rfl
  rw [h2] at h1
  exact h1.trans hj

/-- **A late terminal for a fixed pair.** Let `H` be a represented end of a metric configuration, with Busemann
function `B`, and `z k` terminals tending to `U` such that at every root and depth the geodesics to `z k` are
eventually longer than the depth and begin with the first steps of `H`. For every pair `(x, y)` and every bound
`M`, `δ > 0`, there is a terminal `w` of norm at least `M`, at distance less than `δ` from `U` in direction,
at which the ordinary difference `T(x, w) - T(y, w)` is the Busemann difference `B x y`. -/
theorem collectionCofinal_exists_terminal (ω : Config) (hω : IsMetricConfig ω) (H : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : IsRepresentedEnd ω H) (B : ℤ × ℤ → ℤ × ℤ → ℝ) (hB : IsBusemann ω (H 0) B) (U : Set Plane)
    (z : ℕ → ℤ × ℤ) (hzU : Tendsto z atTop (terminalFilter U))
    (hz : ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
      m < p.length ∧ ∀ l ≤ m, p.getVert l = H x l)
    (x y : ℤ × ℤ) (M δ : ℝ) (hδ : 0 < δ) :
    ∃ w : ℤ × ℤ, M ≤ ‖toPlane w‖ ∧ Metric.infDist (unitDir w) U < δ ∧
      (passageTime ω x w : ℝ) - passageTime ω y w = B x y := by
  have h1 := collectionCofinal_eventually_norm hzU M
  have h2 := collectionCofinal_eventually_infDist hzU hδ
  have h3 := AhlbergHoffman.A2.Faces.eventually_passageTime_sub_eq_busemann ω hω H hH B hB z hz x y
  obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨z k, hk1, hk2, hk3⟩

/-- A convergent subsequence of the directions of terminals close to a compact set `U`: if
`dist(unitDir (w n), U) < 1 / (n + 1)` for all `n`, then along every subsequence `φ` there is a further
subsequence along which `unitDir (w n)` converges to a point of `U`. -/
theorem collectionCofinal_subseq_limit {U : Set Plane} (hUc : IsCompact U) (hUne : U.Nonempty)
    (w : ℕ → ℤ × ℤ) (hw : ∀ n : ℕ, Metric.infDist (unitDir (w n)) U < 1 / ((n : ℝ) + 1))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ u ∈ U, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => unitDir (w (φ (ψ k)))) atTop (𝓝 u) := by
  have hex : ∀ k : ℕ, ∃ a ∈ U, dist (unitDir (w (φ k))) a < 1 / ((φ k : ℝ) + 1) := fun k =>
    (Metric.infDist_lt_iff hUne).1 (hw (φ k))
  choose a haU had using hex
  obtain ⟨u, huU, ψ, hψ, hψlim⟩ := hUc.tendsto_subseq haU
  refine ⟨u, huU, ψ, hψ, ?_⟩
  refine hψlim.congr_dist ?_
  have hlim : Tendsto (fun k => 1 / (((φ (ψ k) : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact h0.comp (hφ.comp hψ).tendsto_atTop
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hlim
  rw [dist_comm]
  exact (had (ψ k)).le

/-- If `(n + 1) (R n + 1) ≤ ‖w n‖` for all `n` and `R n → ∞`, then `‖w n‖ / R n → ∞`. -/
theorem collectionCofinal_ratio_tendsto {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (w : ℕ → ℤ × ℤ)
    (hw : ∀ n : ℕ, ((n : ℝ) + 1) * (R n + 1) ≤ ‖toPlane (w n)‖) :
    Tendsto (fun n => ‖toPlane (w n)‖ / R n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [hR.eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ hn]
  nlinarith [hw n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end AhlbergHoffman.A2.Prescribed
