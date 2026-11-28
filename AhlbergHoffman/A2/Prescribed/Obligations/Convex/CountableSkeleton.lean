/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CountableSkeletonAux
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A countable dense skeleton of `E_*` containing the segment endpoints
Part III, Section 5.3 ("a deterministic countable dense Q in E_* including both endpoints of every nontrivial I_p").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A countable dense skeleton of `E_*` containing the segment endpoints** (Part III, Section 5.3). There is
a countable set `Q ⊆ E_*` which is dense in `E_*` and contains the extreme points of every nontrivial supporting segment
`I_p`. -/
theorem exists_countable_skeleton (μ : PlaneNorm) :
    ∃ Q : Set (Plane →L[ℝ] ℝ), Q.Countable ∧ Q ⊆ extremeSlopes μ ∧ extremeSlopes μ ⊆ closure Q ∧
      ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
        (supportSet μ p).extremePoints ℝ ⊆ Q := by
  classical
  have : ProperSpace (Plane →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have : SecondCountableTopology (Plane →L[ℝ] ℝ) := secondCountable_of_proper
  obtain ⟨S, hSc, hSE, hES⟩ := TopologicalSpace.exists_countable_dense_subset (extremeSlopes μ)
  -- the extreme points of the segments over corner directions
  let ends : Set (Plane →L[ℝ] ℝ) :=
    ⋃ u ∈ {u : Plane | IsCornerDirection μ u},
      (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ
  have hends_countable : ends.Countable :=
    (countable_setOf_isCornerDirection μ).biUnion fun u hu =>
      (skeletonAux_finite_extremePoints_supportSet μ hu.2.1).countable
  refine ⟨S ∪ ends, hSc.union hends_countable, ?_, hES.trans (closure_mono subset_union_left),
    fun p hp hnt => ?_⟩
  · refine union_subset hSE fun e he => ?_
    obtain ⟨u, hu, hue⟩ := mem_iUnion₂.mp he
    exact extremePoints_supportSet_subset μ _ hu.2.1 hue
  · obtain ⟨u, hu, hup⟩ := skeletonAux_exists_isCornerDirection μ ⟨hp, hnt⟩
    refine fun e he => Or.inr (mem_iUnion₂.mpr ⟨u, hu, ?_⟩)
    rw [hup]
    exact he

end AhlbergHoffman.A2.Prescribed
