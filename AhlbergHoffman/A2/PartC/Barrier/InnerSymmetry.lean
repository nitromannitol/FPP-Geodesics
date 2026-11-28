/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceEndOrder
public import AhlbergHoffman.A2.Shape.SymmetryAux
public import AhlbergHoffman.R418.Exist.Projection

/-! # Rotation of measurable directed rooted rays -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem wt_rotateConfig (ω : Config) (u v : ℤ × ℤ) :
    R418.Exist.wt (rotateConfig ω) u v = R418.Exist.wt ω (gridRot u) (gridRot v) := by
  by_cases h : grid.Adj u v
  · have h' : grid.Adj (gridRot u) (gridRot v) := gridRot.map_adj_iff.mpr h
    simp only [R418.Exist.wt, h, h', dite_true]
    rfl
  · have h' : ¬ grid.Adj (gridRot u) (gridRot v) := fun hg => h (gridRot.map_rel_iff.mp hg)
    simp only [R418.Exist.wt, h, h', dite_false]

theorem ray_rotateConfig {ω : Config} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays (rotateConfig ω) 0) :
    (fun n => gridRot (g n)) ∈ rays ω 0 := by
  refine ⟨?_, ?_⟩
  · change gridRot (g 0) = 0
    rw [hg.1, gridRot_zero]
  · have hg' := (R418.Exist.isRay_iff (rotateConfig ω) g).mp hg.2
    apply (R418.Exist.isRay_iff ω _).mpr
    refine ⟨fun n => gridRot.map_adj_iff.mpr (hg'.1 n), ?_⟩
    intro i n
    have h := hg'.2 i n
    simp only [wt_rotateConfig] at h
    rw [show passageTime (rotateConfig ω) (g i) (g (i + n)) =
      passageTime ω (gridRot (g i)) (gridRot (g (i + n))) from
        passageTime_mapEdgeSet gridRot ω (g i) (g (i + n))] at h
    exact h

theorem norm_planeRot (x : Plane) : ‖planeRot x‖ = ‖x‖ := by
  have h := norm_rotInvL (planeRot x)
  rw [rotInvL_planeRot] at h
  exact h.symm

theorem unitDir_gridRot (z : ℤ × ℤ) : unitDir (gridRot z) = planeRot (unitDir z) := by
  have hp : toPlane (gridRot z) = planeRot (toPlane z) := by
    ext i
    fin_cases i <;> simp [toPlane, gridRot, planeRot]
  rw [unitDir, hp, norm_planeRot]
  ext i
  fin_cases i <;> simp [unitDir, planeRot]

theorem dir_eq_singleton_of_tendsto {g : ℕ → ℤ × ℤ} {w : Plane} (hw : ‖w‖ = 1)
    (hlim : Tendsto (fun n => unitDir (g n)) atTop (𝓝 w)) : dir g = {w} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hw, hlim.mapClusterPt⟩, ?_⟩
  intro v hv
  obtain ⟨φ, hφ, hφlim⟩ := hv.2.tendsto_subseq
  exact tendsto_nhds_unique hφlim (hlim.comp hφ.tendsto_atTop)

theorem exists_rotated_directed_ray (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : Config → ℕ → ℤ × ℤ)
    (hGm : ∀ k, Measurable fun ω => G ω k) {w : Plane}
    (hG : ∀ᵐ ω ∂P, G ω ∈ rays ω 0 ∧ dir (G ω) = {w}) :
    ∃ H : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => H ω k) ∧
      ∀ᵐ ω ∂P, H ω ∈ rays ω 0 ∧ dir (H ω) = {planeRot w} := by
  let H : Config → ℕ → ℤ × ℤ := fun ω n => gridRot (G (rotateConfig ω) n)
  refine ⟨H, fun k => (measurable_of_countable gridRot).comp
    ((hGm k).comp hP.symmetric.1.measurable), ?_⟩
  filter_upwards [hP.symmetric.1.quasiMeasurePreserving.ae hG,
    hP.symmetric.1.quasiMeasurePreserving.ae (ae_isMetricConfig P hP)] with ω hG hω
  have hnorm : ‖w‖ = 1 := by
    have hw : w ∈ dir (G (rotateConfig ω)) := hG.2 ▸ mem_singleton w
    exact hw.1
  have hlim : Tendsto (fun n => unitDir (G (rotateConfig ω) n)) atTop (𝓝 w) := by
    simpa only [hG.2, nhdsSet_singleton] using OuterConeArcs.ray_tendsto_dir hω hG.1
  have hcont : Continuous planeRot := by
    change Continuous (fun x : Plane => !₂[-x 1, x 0])
    fun_prop
  have hlim' : Tendsto (fun n => unitDir (H ω n)) atTop (𝓝 (planeRot w)) := by
    simpa only [H, unitDir_gridRot, Function.comp_def] using (hcont.tendsto w).comp hlim
  exact ⟨ray_rotateConfig hG.1,
    dir_eq_singleton_of_tendsto ((norm_planeRot w).trans hnorm) hlim'⟩

theorem exists_negated_directed_ray (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : Config → ℕ → ℤ × ℤ)
    (hGm : ∀ k, Measurable fun ω => G ω k) {w : Plane}
    (hG : ∀ᵐ ω ∂P, G ω ∈ rays ω 0 ∧ dir (G ω) = {w}) :
    ∃ H : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => H ω k) ∧
      ∀ᵐ ω ∂P, H ω ∈ rays ω 0 ∧ dir (H ω) = {-w} := by
  obtain ⟨H, hHm, hH⟩ := exists_rotated_directed_ray P hP G hGm hG
  obtain ⟨K, hKm, hK⟩ := exists_rotated_directed_ray P hP H hHm hH
  refine ⟨K, hKm, ?_⟩
  filter_upwards [hK] with ω hK
  have hrot : planeRot (planeRot w) = -w := by
    ext i
    fin_cases i <;> simp [planeRot]
  simpa only [hrot] using hK

end AhlbergHoffman.A2.PartC.Barrier
