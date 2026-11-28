/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07Class

/-!
# The common direction set of interior rays

Conditional on the planar step `PlanarHitConv`: the hitting pattern of a countable family of balls is
deterministic, and it determines the direction set.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.B07

open GapSetAux

/-- A countable family of small balls: centres in a dense sequence, rational radii. -/
noncomputable def ballFam (i : ℕ × ℚ) : Set Plane :=
  Metric.ball (TopologicalSpace.denseSeq Plane i.1) (i.2 : ℝ)

/-- The admissible indices: radius in `(0, 1)`. -/
def ballIdx (i : ℕ × ℚ) : Prop := 0 < (i.2 : ℝ) ∧ (i.2 : ℝ) < 1

theorem isSmallBall_ballFam {i : ℕ × ℚ} (h : ballIdx i) : IsSmallBall (ballFam i) :=
  ⟨_, _, h.1, h.2, rfl⟩

theorem exists_ball_sep {C : Set Plane} (hC : IsClosed C) {u : Plane} (hu : u ∉ C) :
    ∃ i, ballIdx i ∧ u ∈ ballFam i ∧ Disjoint (ballFam i) C := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hC.isOpen_compl u hu
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Plane).exists_dist_lt u
    (show 0 < min (ε / 4) (1 / 2) from lt_min (by linarith) (by norm_num))
  have hd1 : dist u (TopologicalSpace.denseSeq Plane n) < ε / 4 := hn.trans_le (min_le_left _ _)
  have hd2 : dist u (TopologicalSpace.denseSeq Plane n) < 1 / 2 := hn.trans_le (min_le_right _ _)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show dist u (TopologicalSpace.denseSeq Plane n) <
    min (ε / 2) 1 from lt_min (by linarith) (by linarith))
  have hr3 : (r : ℝ) < ε / 2 := hr2.trans_le (min_le_left _ _)
  have hr4 : (r : ℝ) < 1 := hr2.trans_le (min_le_right _ _)
  refine ⟨(n, r), ⟨dist_nonneg.trans_lt hr1, hr4⟩, hr1, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxC
    have hx' : dist x (TopologicalSpace.denseSeq Plane n) < r := hx
    have : x ∈ Metric.ball u ε := by
      rw [Metric.mem_ball]
      calc dist x u ≤ dist x (TopologicalSpace.denseSeq Plane n) +
          dist (TopologicalSpace.denseSeq Plane n) u := dist_triangle _ _ _
        _ < ε := by rw [dist_comm (TopologicalSpace.denseSeq Plane n) u]; linarith
    exact hεs this hxC

/-- The set of unit directions all of whose basic neighbourhoods are in the pattern `T`. -/
def patternSet (T : Set (ℕ × ℚ)) : Set Plane :=
  {u | ‖u‖ = 1 ∧ ∀ i, ballIdx i → u ∈ ballFam i → i ∈ T}

theorem dir_eq_patternSet {T : Set (ℕ × ℚ)} {g : ℕ → ℤ × ℤ} (hK : IsCompact (dir g))
    (hpat : ∀ i, ballIdx i → (g ∈ hitSet (ballFam i) ↔ i ∈ T)) : dir g = patternSet T := by
  ext u
  constructor
  · intro hu
    exact ⟨hu.1, fun i hi hui => (hpat i hi).1 ⟨u, hu, hui⟩⟩
  · rintro ⟨hu1, h⟩
    by_contra hnot
    obtain ⟨i, hi, hui, hdis⟩ := exists_ball_sep hK.isClosed hnot
    obtain ⟨w, hw1, hw2⟩ := (hpat i hi).2 (h i hi hui)
    exact Set.disjoint_left.1 hdis hw2 hw1

end AhlbergHoffman.A2.PartB.B07
