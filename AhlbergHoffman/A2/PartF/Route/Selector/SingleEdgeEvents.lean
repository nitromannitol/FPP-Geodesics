/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesProb
public import AhlbergHoffman.A2.Statements.Main.MovingRoots
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Statements.Main.IsShapeNormUnique

/-! # Good events for single-edge recovery -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace SelectorAux

theorem norm_le_coordinate_sum {μ : PlaneNorm}
    (hrot : ∀ z, μ.1 (planeRot z) = μ.1 z) (z : Plane) :
    μ.1 z ≤ μ.1 (toPlane (1, 0)) * (|z 0| + |z 1|) := by
  have he : μ.1 (toPlane (0, 1)) = μ.1 (toPlane (1, 0)) := by
    have heq : planeRot (toPlane (1, 0)) = toPlane (0, 1) := by
      ext i; fin_cases i <;> norm_num [planeRot, toPlane]
    rw [← heq]; exact hrot _
  have hz : z = z 0 • toPlane (1, 0) + z 1 • toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [toPlane]
  calc
    μ.1 z = μ.1 (z 0 • toPlane (1, 0) + z 1 • toPlane (0, 1)) := congrArg μ.1 hz
    _ ≤ μ.1 (z 0 • toPlane (1, 0)) + μ.1 (z 1 • toPlane (0, 1)) := map_add_le_add _ _ _
    _ = μ.1 (toPlane (1, 0)) * (|z 0| + |z 1|) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, he, Real.norm_eq_abs, Real.norm_eq_abs]; ring

def boundaryTimeEvent (A : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : Vertex, max |x.1| |x.2| = (n : ℤ) →
    max |y.1| |y.2| = ((2 * n : ℕ) : ℤ) → (passageTime ω x y : ℝ) ≤ A * n}

theorem measurableSet_boundaryTimeEvent (A : ℝ) (n : ℕ) :
    MeasurableSet (boundaryTimeEvent A n) := by
  simp only [boundaryTimeEvent, ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (Shape.measurable_passageTime_real x y) measurable_const

theorem ae_eventually_boundaryTimeEvent (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {A : ℝ}
    (hA : 6 * μ.1 (toPlane (1, 0)) < A) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ boundaryTimeEvent A n := by
  obtain ⟨ν, hν, hνtc⟩ := exists_isShapeNorm_eq_timeConstant P hP.toShapeHypotheses
  have hμν := isShapeNorm_unique P hμ hν
  have hrot := fun z => (isShapeNorm_symmetric P hP.symmetric hμ z).1
  filter_upwards [ae_moving_roots_of_assumptionA2 P hP] with ω hω
  filter_upwards [hω 2 (A - 6 * μ.1 (toPlane (1, 0))) (sub_pos.mpr hA)] with n hn
  intro x y hx hy
  have hx1 : |(x.1 : ℝ)| ≤ n := by exact_mod_cast (le_max_left _ _).trans hx.le
  have hx2 : |(x.2 : ℝ)| ≤ n := by exact_mod_cast (le_max_right _ _).trans hx.le
  have hy1 : |(y.1 : ℝ)| ≤ 2 * n := by exact_mod_cast (le_max_left _ _).trans hy.le
  have hy2 : |(y.2 : ℝ)| ≤ 2 * n := by exact_mod_cast (le_max_right _ _).trans hy.le
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have herr := hn x y ⟨by linarith, by linarith⟩ ⟨hy1, hy2⟩
  have htc : timeConstant P (y - x) = μ.1 (toPlane (y - x)) := by rw [hμν]; exact (hνtc _).symm
  rw [htc] at herr
  have hb := norm_le_coordinate_sum hrot (toPlane (y - x))
  have hd1 : |(toPlane (y - x)) 0| ≤ 3 * n := by
    have hb1 : |(y.1 : ℝ) - x.1| ≤ |(y.1 : ℝ)| + |(x.1 : ℝ)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (y.1 : ℝ) 0 (x.1 : ℝ)
    change |((y.1 - x.1 : ℤ) : ℝ)| ≤ 3 * n
    rw [Int.cast_sub]
    linarith
  have hd2 : |(toPlane (y - x)) 1| ≤ 3 * n := by
    have hb2 : |(y.2 : ℝ) - x.2| ≤ |(y.2 : ℝ)| + |(x.2 : ℝ)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (y.2 : ℝ) 0 (x.2 : ℝ)
    change |((y.2 - x.2 : ℤ) : ℝ)| ≤ 3 * n
    rw [Int.cast_sub]
    linarith
  have hbound : μ.1 (toPlane (y - x)) ≤ 6 * μ.1 (toPlane (1, 0)) * n := by
    have hnon := apply_nonneg μ.1 (toPlane (1, 0))
    nlinarith
  have hu := (abs_le.mp herr).2
  nlinarith

end SelectorAux

theorem Route.F609 (hF413 : Stmt.F413) : Stmt.F609 := by
  intro P _ hP μ hμ t δ γ hc A hA
  obtain ⟨L, D, hL, hD, hlim, hprop⟩ := hF413 P hP hc
  have hE := SelectorAux.measurableSet_boundaryTimeEvent A
  refine ⟨L, fun n => D n ∩ SelectorAux.boundaryTimeEvent A n, hL,
    fun n => (hD n).inter (hE n), PartD.heavy_tendsto_inter hD hE hlim
      (PartD.heavy_tendsto_of_ae_eventually hE
        (SelectorAux.ae_eventually_boundaryTimeEvent P hP hμ hA)), ?_⟩
  intro n ω hω
  exact ⟨(hprop n ω hω.1).1, (hprop n ω hω.1).2, hω.2⟩

end AhlbergHoffman.A2.PartF
