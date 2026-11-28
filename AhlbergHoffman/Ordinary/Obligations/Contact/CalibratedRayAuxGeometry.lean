/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
import AhlbergHoffman.Infra.Shape.Theorem
import AhlbergHoffman.R418.Trap.Shift

/-!
# Calibrated rays: directions of a ray seen from its root

Source: Part I, Section 8 ("The ray's directions lie in `K_s` by (7.5) applied to
retained prefixes").

The limiting directions of `g_k - x` and of `g_k` coincide when `g_k → ∞`:

* `CalibratedRayAux.one_le_norm_toPlane`: a nonzero lattice vector has norm at least `1`;
* `CalibratedRayAux.mapClusterPt_unitDir_sub_succ`: a cluster point of `unitDir (g k)` is a cluster point of
  `unitDir (g (n + 1) - x)`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.CalibratedRayAux

/-- The displacement of a difference of lattice points. -/
theorem toPlane_sub (a b : ℤ × ℤ) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A nonzero lattice vector has norm at least `1`. -/
theorem one_le_norm_toPlane {v : ℤ × ℤ} (hv : v ≠ 0) : 1 ≤ ‖toPlane v‖ := by
  have h0 : |(v.1 : ℝ)| ≤ ‖toPlane v‖ := by
    simpa [toPlane] using PiLp.norm_apply_le (toPlane v) 0
  have h1 : |(v.2 : ℝ)| ≤ ‖toPlane v‖ := by
    simpa [toPlane] using PiLp.norm_apply_le (toPlane v) 1
  by_cases h : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h h2)
    have : (1 : ℝ) ≤ |(v.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    linarith
  · have : (1 : ℝ) ≤ |(v.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    linarith

/-- Translating a far site by a fixed vector moves its direction by at most `2 |x| / |a|`. -/
theorem dist_unitDir_sub_le {a x : ℤ × ℤ} (ha : a ≠ 0) :
    dist (unitDir (a - x)) (unitDir a) ≤ 2 * ‖toPlane x‖ / ‖toPlane a‖ := by
  have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (a - x)) (Shape.toPlane_ne_zero ha)
  have e : ‖toPlane (a - x) - toPlane a‖ = ‖toPlane x‖ := by
    rw [toPlane_sub, sub_sub_cancel_left, norm_neg]
  rw [e] at h
  rw [dist_eq_norm]
  unfold unitDir
  exact h

/-- The directions of `g n - x` and of `g n` are asymptotically equal when `g n → ∞`. -/
theorem tendsto_dist_unitDir_sub {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) (x : ℤ × ℤ) :
    Tendsto (fun n => dist (unitDir (g n - x)) (unitDir (g n))) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg
  have h0 : Tendsto (fun n => 2 * ‖toPlane x‖ / ‖toPlane (g n)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h0
  filter_upwards [hg.eventually (Set.finite_singleton (0 : ℤ × ℤ)).compl_mem_cofinite] with n hn
  exact dist_unitDir_sub_le hn

/-- A cluster point of a sequence is a cluster point of every sequence at distance tending to `0` from it. -/
theorem mapClusterPt_of_tendsto_dist {α : Type*} {l : Filter α} {a b : α → Plane} {u : Plane}
    (h : MapClusterPt u l a) (hd : Tendsto (fun n => dist (b n) (a n)) l (𝓝 0)) :
    MapClusterPt u l b := by
  rw [mapClusterPt_iff_frequently] at h ⊢
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hev : ∀ᶠ n in l, dist (b n) (a n) < ε / 2 := (tendsto_order.1 hd).2 _ (half_pos hε)
  refine ((h _ (Metric.ball_mem_nhds u (half_pos hε))).and_eventually hev).mono fun n hn => hball ?_
  rw [Metric.mem_ball]
  have h1 : dist (a n) u < ε / 2 := hn.1
  calc dist (b n) u ≤ dist (b n) (a n) + dist (a n) u := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn.2 h1
    _ = ε := add_halves ε

/-- A cluster point of a sequence is a cluster point of its shift. -/
theorem mapClusterPt_succ {F : ℕ → Plane} {u : Plane} (h : MapClusterPt u atTop F) :
    MapClusterPt u atTop (fun n => F (n + 1)) := by
  have e : map (fun n : ℕ => F (n + 1)) atTop = map F atTop := by
    rw [show (fun n : ℕ => F (n + 1)) = F ∘ (fun n => n + 1) from rfl, ← Filter.map_map,
      map_add_atTop_eq_nat]
  unfold MapClusterPt at h ⊢
  rwa [e]

/-- A cluster point `u` of `unitDir (g k)` is a cluster point of `unitDir (g (n + 1) - x)`, if `g k → ∞`. -/
theorem mapClusterPt_unitDir_sub_succ {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) (x : ℤ × ℤ) {u : Plane}
    (hu : MapClusterPt u atTop (fun k => unitDir (g k))) :
    MapClusterPt u atTop (fun n => unitDir (g (n + 1) - x)) :=
  mapClusterPt_of_tendsto_dist (mapClusterPt_succ hu)
    ((tendsto_dist_unitDir_sub hg x).comp (tendsto_add_atTop_nat 1))

end AhlbergHoffman.Ordinary.CalibratedRayAux
