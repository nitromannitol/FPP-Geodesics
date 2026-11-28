/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Atomless
public import AhlbergHoffman.A2.Shape.Radial
public import AhlbergHoffman.A2.Shape.Norm
public import AhlbergHoffman.A2.Shape.Dyadic
public import AhlbergHoffman.A2.Shape.Energy
public import AhlbergHoffman.A2.Shape.Geodesics
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.Infra.RayGlue

/-!
# Consequences of the shape layer (part 2)

The following are proved from the other results in `A2/Shape` (and existing proved lemmas of the A1
development):

* atomless and positive weights: atomless weights, and a countable union over the edges;
* the shape theorem: the norm `μ` agreeing with the time constant, radial limits, the energy bound and the
  deterministic fixed-root shape theorem, with `Convex.exists_le_mul_norm`; the symmetries: quarter-turn
  and reflection invariance;
* unique geodesics: the two previous items, finite balls, existence of geodesics, no ties and
  `Glue.isPath_of_isGeodesic` (geodesic walks are paths when the weights are positive), as in the
  A1 proof in `Providers/AePosAndExistsUniqueGeodesic.lean`;
* remote roots: the shape theorem and the remote-root estimate;
* moving roots: the shape theorem, remote roots, the shape estimate at every root and moving roots from
  remote roots.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.Spine

/-- **Atomless and positive weights.** -/
theorem measure_weight_eq_zero_and_ae_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hties : HasNoTies P) :
    (∀ (e : Edge) (s : ℝ≥0), P {ω | ω e = s} = 0) ∧ ∀ᵐ ω ∂P, ∀ e : Edge, 0 < ω e := by
  refine ⟨measure_weight_eq_zero hinv hties, ?_⟩
  rw [ae_all_iff]
  intro e
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_weight_eq_zero hinv hties e 0)]
    with ω hω
  exact pos_iff_ne_zero.2 hω

/-- **The shape theorem** under the shape hypotheses. -/
theorem exists_isShapeNorm_eq_timeConstant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : ShapeHypotheses P) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ ∧ ∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z := by
  obtain ⟨μ, hμ⟩ := exists_planeNorm_eq_timeConstant hP.ergodic.1 hP.moment hP.shapeBounded
  obtain ⟨A, -, hA⟩ := Convex.exists_le_mul_norm μ.1
  obtain ⟨p, hp, hen⟩ := exists_ae_energy_bound hP.ergodic hP.moment
  have hrad : ∀ᵐ ω ∂P, ∀ q : ℤ × ℤ, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n)
      atTop (𝓝 (μ.1 (toPlane q))) := by
    rw [ae_all_iff]
    intro q
    rw [hμ q]
    exact ae_tendsto_passageTime_div_timeConstant hP.ergodic hP.moment q
  refine ⟨μ, ?_, hμ⟩
  filter_upwards [hrad, hen] with ω h1 h2
  exact tendsto_of_radial_of_energy μ.1 hA hp ω h1 h2

/-- **The shape theorem, symmetries.** -/
theorem isShapeNorm_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsLatticeSymmetric P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ x : Plane, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x := fun x =>
  ⟨isShapeNorm_planeRot hP.1 hμ x, isShapeNorm_planeRefl hP.2 hμ x⟩

/-- **Unique geodesics.** -/
theorem ae_pos_and_existsUnique_geodesic_of_shapeHypotheses (P : Measure Config)
    [IsProbabilityMeasure P] (hP : ShapeHypotheses P) (hties : HasNoTies P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_eq_timeConstant P hP
  filter_upwards [(measure_weight_eq_zero_and_ae_pos P hP.ergodic.1 hties).2, hμ,
    ae_walkCost_ne_of_hasNoTies hties] with ω hpos hshape hne
  refine ⟨hpos, fun u v => ?_⟩
  obtain ⟨γ, hγ, hgγ⟩ :=
    exists_isPath_isGeodesic_of_finite ω u (finite_passageTime_le_of_tendsto μ ω hshape u) v
  refine ⟨γ, hgγ, fun p hp => ?_⟩
  by_contra hpγ
  exact hne u v p γ (Glue.isPath_of_isGeodesic hpos hp) hγ hpγ (hp.trans hgγ.symm)

/-- **Remote roots.** -/
theorem ae_remote_roots (P : Measure Config) [IsProbabilityMeasure P] (hP : ShapeHypotheses P) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - timeConstant P z| ≤
        η * max ‖toPlane x‖ ‖toPlane z‖ := by
  obtain ⟨μ, hμ, hagree⟩ := exists_isShapeNorm_eq_timeConstant P hP
  filter_upwards [ae_remote_roots_of_isShapeNorm hP.ergodic hμ] with ω hω
  simpa only [hagree] using hω

/-- **Moving roots.** -/
theorem ae_moving_roots (P : Measure Config) [IsProbabilityMeasure P] (hP : ShapeHypotheses P) :
    ∀ᵐ ω ∂P, ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) → (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - timeConstant P (y - x)| ≤ η * n := by
  obtain ⟨μ, hμ, hagree⟩ := exists_isShapeNorm_eq_timeConstant P hP
  filter_upwards [ae_remote_roots P hP, ae_forall_root_tendsto_of_isShapeNorm hP.ergodic.1 hμ]
    with ω hfar hroot
  intro R η hη
  refine moving_roots_of_remote_roots ω (timeConstant P) hfar (fun x => ?_) R η hη
  simpa only [hagree] using hroot x

end AhlbergHoffman.A2.Spine
