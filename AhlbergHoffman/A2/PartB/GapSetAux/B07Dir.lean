/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07Hit

/-!
# Directions of translated rays
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.B07

theorem mapClusterPt_of_dist_tendsto {f₁ f₂ : ℕ → Plane}
    (h : Tendsto (fun k => dist (f₁ k) (f₂ k)) atTop (𝓝 0)) {u : Plane}
    (hu : MapClusterPt u atTop f₁) : MapClusterPt u atTop f₂ := by
  rw [mapClusterPt_iff_frequently] at hu ⊢
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  have hev : ∀ᶠ k in atTop, dist (f₁ k) (f₂ k) < ε / 2 :=
    h.eventually (Iio_mem_nhds (by linarith))
  have hfr := hu (Metric.ball u (ε / 2)) (Metric.ball_mem_nhds _ (by linarith))
  refine (hfr.and_eventually hev).mono fun k ⟨hk2, hk1⟩ => ?_
  apply hεs
  rw [Metric.mem_ball] at hk2 ⊢
  calc dist (f₂ k) u ≤ dist (f₂ k) (f₁ k) + dist (f₁ k) u := dist_triangle _ _ _
    _ < ε := by rw [dist_comm]; linarith

theorem dir_add_eq {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (z : ℤ × ℤ) : dir (fun k => g k + z) = dir g := by
  have hesc := R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hg
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hesc
  have hd : Tendsto (fun k => 2 * ‖toPlane z‖ / ‖toPlane (g k)‖) atTop (𝓝 0) := by
    have := hnorm.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using this.const_mul (2 * ‖toPlane z‖)
  have hdist : Tendsto (fun k => dist (unitDir (g k + z)) (unitDir (g k))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_ hd
    filter_upwards [hesc.eventually (eventually_cofinite_ne 0)] with k hk
    rw [dist_eq_norm, R418.Frame.unitDir_eq, R418.Frame.unitDir_eq]
    refine (R418.Trap.norm_unitDir_sub_le (Shape.toPlane_ne_zero hk)).trans (le_of_eq ?_)
    rw [R418.toPlane_add, add_sub_cancel_left]
  have hdist' : Tendsto (fun k => dist (unitDir (g k)) (unitDir (g k + z))) atTop (𝓝 0) := by
    simpa only [dist_comm] using hdist
  ext u
  simp only [dir, mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨mapClusterPt_of_dist_tendsto hdist,
    mapClusterPt_of_dist_tendsto hdist'⟩

theorem hitSet_add {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (z : ℤ × ℤ) (O : Set Plane) :
    (fun k => g k + z) ∈ hitSet O ↔ g ∈ hitSet O := by
  simp only [hitSet, mem_ofPred_eq, dir_add_eq hω hg z]

theorem hitSet_congr {O : Set Plane} {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) :
    g ∈ hitSet O ↔ h ∈ hitSet O := by
  simp only [hitSet, mem_ofPred_eq, AhlbergHoffman.A2.PartA.dir_eq_of_coalesce hc]

end AhlbergHoffman.A2.PartB.B07
