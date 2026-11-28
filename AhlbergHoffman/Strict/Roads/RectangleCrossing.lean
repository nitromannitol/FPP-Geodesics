/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TotalCrossing
public import AhlbergHoffman.Strict.Roads.LowerNeighborhood

/-! # A total original-input crossing satisfying the saving interface

The actual central path is
measurable, self-avoiding, uniformly long and confined to the deterministic
finite region. Its saving is retained by every successful first-route
selection on the original probability-one event.
-/

@[expose] public noncomputable section

open MeasureTheory SimpleGraph List

namespace AhlbergHoffman.Strict.Roads

open R415.P1

local instance rectangleCrossingMeasurableSIPath : MeasurableSpace SIPath := ⊤

def crossingThreshold (ℓ : Plane →L[ℝ] ℝ) (n : ℕ+) : ℕ :=
  ⌈(n : ℝ)/(2*(‖ℓ‖+1))⌉₊

theorem one_le_crossingThreshold (ℓ : Plane →L[ℝ] ℝ) (n : ℕ+) :
    1 ≤ crossingThreshold ℓ n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  exact Nat.ceil_pos.mpr (div_pos hn (by positivity))

theorem exists_rectangle_selected_crossing
    {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) {n : ℕ+} {U : PrivateField}
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (hza : toPlane za = (n : ℝ) • directionA g)
    (hdir : 1/2 ≤ f.h (directionA g))
    (herror : ‖f.h‖ * ‖g.frame.symm.toContinuousLinearMap‖ * ((g.s : ℝ)/1000) ≤ 1/4)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ (g.s : ℝ)/1000) :
    letI := U.sampleMeasurable
    ∃ ρ : Config × (U.Index → U.Sample) → SIPath,
      si_selected_crossing (siRegionEdges (rectangleRegion g n za)) (crossingThreshold f.h n) ρ ∧
        ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ p : SIPath,
          rectangleFirst g RA RB za zb q = some p → (ρ q).walk.darts <+ p.walk.darts := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hs := road_s_bounds g
  have hr : 0 ≤ (g.s : ℝ)/1000 := (div_pos hs.1 (by norm_num)).le
  have hr1 : (g.s : ℝ)/1000 ≤ 1/100 := by linarith only [hs.2]
  let ρ₀ (q : Config × (U.Index → U.Sample)) := centralCrossing (RA.rule q)
  have hρ₀ : Measurable ρ₀ :=
    measurable_centralCrossing ((measurable_road_rule_iff _).mpr RA.measurable_rule)
  have hvalid : ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      (ρ₀ q).walk.IsPath ∧ crossingThreshold f.h n ≤ (ρ₀ q).walk.length ∧
        ∀ d ∈ (ρ₀ q).walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ siRegionEdges (rectangleRegion g n za) := by
    filter_upwards [RA.tracking] with q hq
    exact ⟨centralCrossing_isPath _, Nat.ceil_le.mpr (centralCrossing_length_ge _ _ _ _ hdir herror hq),
      centralCrossing_edges_mem_region g za hza _ hr1 hscale hq⟩
  obtain ⟨ρ, hρ, heq⟩ := exists_selected_crossing_ae_eq (P.prod (Measure.infinitePi U.law))
    (siRegionEdges (rectangleRegion g n za)) (crossingThreshold f.h n) ρ₀ hρ₀ hvalid
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [heq, RA.tracking] with q hq htrack
  intro p hp
  rw [hq]
  have hA : g.frame (directionA g) 0 = 1 := by rw [frame_directionA]; norm_num
  have hstep (i : ℤ) : (RA.rule q).1.2 (i+1) - (RA.rule q).1.2 i ≤ 3*((g.s : ℝ)/1000) := by
    have hh := clock_step_le_of_tracking (RA.rule q) g.frame _ 0 hn 0 hA
      (by simpa only [zero_add] using htrack) i
    linarith only [hh, hscale]
  exact centralCrossing_retained_in_firstRoute g _ _ _ _ hr hr1 htrack hstep hp

end AhlbergHoffman.Strict.Roads
