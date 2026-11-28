/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RetainedCrossing
public import AhlbergHoffman.Strict.Roads.IsolatedRectangle

/-! # Every edge of the selected central crossing lies in the edited region

The complete edges meeting [99,101]
fit in the closed radius-three oblique ball; loop deletion preserves this
confinement and the two-endpoint definition of the finite edge set.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem central_record_vertices_mem_region {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) {n : ℕ+} (za : ℤ × ℤ)
    (hza : toPlane za = (n : ℝ) • directionA g) (R : ParametrizedWalk)
    {r : ℝ} (hr1 : r ≤ 1/100)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ r)
    (hR : ∀ u : ℝ, ‖g.frame ((1/(n : ℝ)) • walkPoint R u - R.1.2 u • directionA g)‖ ≤ r) :
    ∀ x ∈ (recordWalk R 99 101).walk.support, x ∈ rectangleRegion g n za := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hA : g.frame (directionA g) 0 = 1 := by rw [frame_directionA]; norm_num
  have hstep (i : ℤ) : R.1.2 (i+1) - R.1.2 i ≤ 3*r := by
    have hh := clock_step_le_of_tracking R g.frame _ 0 hn 0 hA
      (by simpa only [zero_add] using hR) i
    linarith only [hh, hscale]
  intro x hx
  obtain ⟨i, hi0, hi1, hix⟩ :=
    (mem_windowWalk_support_iff R (cutParameter_le_lastParameter R (by norm_num)) x).mp hx
  have hc := clock_bounds_of_rounded_cuts R hstep hi0 hi1
  have htime : |R.1.2 i - 100| ≤ 1+3*r := by
    exact abs_le.mpr ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
  have hpos := hR i
  rw [walkPoint_int, hix] at hpos
  have hnorm : ‖g.frame ((1/(n : ℝ)) • toPlane x - (100 : ℝ) • directionA g)‖ ≤ 3 := by
    calc
      _ = ‖g.frame ((1/(n : ℝ)) • toPlane x - R.1.2 i • directionA g) +
          (R.1.2 i-100) • g.frame (directionA g)‖ := by
        rw [← map_smul, ← map_add]
        congr 2
        module
      _ ≤ ‖g.frame ((1/(n : ℝ)) • toPlane x - R.1.2 i • directionA g)‖ +
          ‖(R.1.2 i-100) • g.frame (directionA g)‖ := norm_add_le _ _
      _ ≤ r + (1+3*r) := by
        apply add_le_add hpos
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (norm_frame_directionA_le_one g) (abs_nonneg _)).trans
          (by simpa only [mul_one] using htime)
      _ ≤ 3 := by linarith only [hr1]
  have hz := scaled_period_translate hza (100 : ℤ)
  norm_num only [Int.cast_ofNat] at hz
  rw [← hz, ← smul_sub, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hn), one_div, ← div_eq_inv_mul, div_le_iff₀ hn] at hnorm
  exact (mem_obliqueBall g.frame _ x _).mpr hnorm

theorem walk_edges_mem_region_of_support {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ}
    (p : grid.Walk x y) (hp : ∀ v ∈ p.support, v ∈ S) :
    ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ siRegionEdges S := by
  classical
  intro d hd
  rw [siRegionEdges, Finset.mem_subtype]
  change s(d.fst, d.snd) ∈ S.sym2
  apply Finset.mk_mem_sym2_iff.mpr
  refine ⟨hp _ (p.dart_fst_mem_support_of_mem_darts hd), ?_⟩
  have hrev : d.symm ∈ p.reverse.darts := Walk.mem_darts_reverse.mpr (by simpa only [Dart.symm_symm] using hd)
  have hv := p.reverse.dart_fst_mem_support_of_mem_darts hrev
  change d.snd ∈ p.reverse.support at hv
  apply hp
  simpa only [Walk.support_reverse, List.mem_reverse] using hv

theorem centralCrossing_edges_mem_region {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) {n : ℕ+} (za : ℤ × ℤ)
    (hza : toPlane za = (n : ℝ) • directionA g) (R : ParametrizedWalk)
    {r : ℝ} (hr1 : r ≤ 1/100)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ r)
    (hR : ∀ u : ℝ, ‖g.frame ((1/(n : ℝ)) • walkPoint R u - R.1.2 u • directionA g)‖ ≤ r) :
    ∀ d ∈ (centralCrossing R).walk.darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ siRegionEdges (rectangleRegion g n za) := by
  apply walk_edges_mem_region_of_support
  intro v hv
  exact central_record_vertices_mem_region g za hza R hr1 hscale hR v
    ((recordWalk R 99 101).walk.support_bypass_subset_support hv)

end AhlbergHoffman.Strict.Roads
