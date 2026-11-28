/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.MetricTrim
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.WallShift
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Attainment
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CrossingReduction
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallGeometry
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseSteps
import Mathlib.Tactic

/-! # Vertex-ended attainment of the link infimum

On a nonempty class the infimum of `phasedCost` is attained (`LinkCoding.exists_minimum`: the
phased cost is `Links.cost` plus a term independent of the crossing), at a reduced crossing
whose internal points are lattice vertices (`LinkCoding.exists_reduced_crossing`). Its two
attachments are then moved to the adjacent wall vertices visited by its path
(`MetricTrim.lean`); the band, strip and drawdown pass to the sub-walk, and the clock windows
hold because every wall tracks its line within `s/1000` while the band is `s/50`. The two
walls of a link are a full period apart while lattice edges are shorter than `s/1000`
(`Side.fine`), so the path never goes from one wall to the other inside one edge. The
resulting vertex-ended crossing is a relative code of cost at most the infimum; hence the first
minimizer exists and its cost is the infimum.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Coordinates and wall positions -/

theorem coordinates_sub (I : Run P p S) (w : WorldKey) (x z : Plane) :
    (Links.coordinates I w x).1 - (Links.coordinates I w z).1 =
        I.plan.g.frame ((1 / (I.n : ℝ)) • (x - z)) (Gauges.orientation w) -
          (I.plan.g.s : ℝ) * I.plan.g.frame ((1 / (I.n : ℝ)) • (x - z))
            (Gauges.transverse (Gauges.orientation w)) ∧
      (Links.coordinates I w x).2 - (Links.coordinates I w z).2 =
        I.plan.g.frame ((1 / (I.n : ℝ)) • (x - z)) (Gauges.transverse (Gauges.orientation w)) := by
  have he : (1 / (I.n : ℝ)) • (x - z) = (1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)) -
      (1 / (I.n : ℝ)) • (z - toPlane (Gauges.origin w)) := by
    rw [← smul_sub]
    congr 1
    abel
  have hlin (y : Plane) : Links.coordinates I w y =
      (I.plan.g.frame ((1 / (I.n : ℝ)) • (y - toPlane (Gauges.origin w))) (Gauges.orientation w) -
        (I.plan.g.s : ℝ) * I.plan.g.frame ((1 / (I.n : ℝ)) • (y - toPlane (Gauges.origin w)))
          (Gauges.transverse (Gauges.orientation w)),
        I.plan.g.frame ((1 / (I.n : ℝ)) • (y - toPlane (Gauges.origin w)))
          (Gauges.transverse (Gauges.orientation w))) := rfl
  rw [hlin x, hlin z, he, map_sub]
  refine ⟨?_, ?_⟩
  · simp only [Pi.sub_apply]
    ring
  · simp only [Pi.sub_apply]

theorem frame_directionA (I : Run P p S) :
    I.plan.g.frame (Roads.directionA I.plan.g) 0 = 1 ∧
      I.plan.g.frame (Roads.directionA I.plan.g) 1 = (I.plan.g.s : ℝ) := by
  simp [Roads.directionA]

theorem frame_directionB (I : Run P p S) :
    I.plan.g.frame (Roads.directionB I.plan.g) 0 = (I.plan.g.s : ℝ) ∧
      I.plan.g.frame (Roads.directionB I.plan.g) 1 = 1 := by
  simp [Roads.directionB]

theorem frame_copyDirection_wall (I : Run P p S) (w : WorldKey) (J : ℤ) :
    I.plan.g.frame (Recipes.Integrator.copyDirection I (Gauges.wallCopy I w J))
        (Gauges.transverse (Gauges.orientation w)) = 1 ∧
      I.plan.g.frame (Recipes.Integrator.copyDirection I (Gauges.wallCopy I w J))
        (Gauges.orientation w) = (I.plan.g.s : ℝ) := by
  unfold Recipes.Integrator.copyDirection
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy]
  rcases Fin.exists_fin_two.mp ⟨Gauges.orientation w, rfl⟩ with h | h <;> rw [h]
  · have ht : Gauges.transverse 0 = 1 := rfl
    simp only [ht, Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false]
    exact ⟨(frame_directionB I).2, (frame_directionB I).1⟩
  · have ht : Gauges.transverse 1 = 0 := rfl
    simp only [ht, ite_true]
    exact ⟨(frame_directionA I).1, (frame_directionA I).2⟩

theorem coord1_displacement_wall (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey) (J : ℤ)
    (ω : I.Ω) :
    (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))).1 =
      (1 - (I.plan.g.s : ℝ)^2) * ((J : ℝ) - Gauges.originColumn I w) := by
  rw [Links.coordinates_eq_meshPoint]
  unfold Gauges.meshPoint Gauges.originColumn
  rw [Gauges.displacement, Recipes.Integrator.LinkCoding.MomentEstimates.nominalOrigin_wallCopy,
    Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy, R418.toPlane_add,
    Recipes.Integrator.LocalComparison.offsetVector_toPlane I hdiv]
  have h1 : (1 / (I.n : ℝ)) • (toPlane (J • I.periods (Gauges.orientation w)) +
      Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I w J) ω) •
        toPlane (I.periods (Gauges.transverse (Gauges.orientation w))) -
      toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • toPlane (J • I.periods (Gauges.orientation w)) +
        Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I w J) ω) •
          ((1 / (I.n : ℝ)) • toPlane (I.periods (Gauges.transverse (Gauges.orientation w)))) -
        (1 / (I.n : ℝ)) • toPlane (Gauges.origin w) := by
    module
  rw [h1, map_sub, map_add, abFrame_zsmul_period,
    map_smul (abFrame I.plan.g) (Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I w J) ω)),
    abFrame_period]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne (transverse_ne (Gauges.orientation w)).symm, mul_zero, add_zero]

/-- The wall tracking event of a world point: every wall of every world tracks its line. -/
def WallsTrack (I : Run P p S) (ω : I.Ω) : Prop :=
  ∀ (w : WorldKey) (J : ℤ) (u : ℝ),
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) u -
        toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω)) -
      (Links.wall I w J ω).1.2 u • Recipes.Integrator.copyDirection I (Gauges.wallCopy I w J))‖ ≤
      (I.plan.g.s : ℝ) / 1000

theorem ae_wallsTrack {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (I : Run P p S) : ∀ᵐ ω ∂I.Q F, WallsTrack I ω := by
  have h := ae_all_iff.mpr fun w : WorldKey => ae_all_iff.mpr fun J : ℤ =>
    Recipes.Integrator.ae_road_tracking hPF I w (Gauges.wallCopy I w J)
  filter_upwards [h] with ω hω w J u
  exact hω w J u

section Track

variable (I : Run P p S) (ω : I.Ω) (hT : WallsTrack I ω)
include hT

theorem track_components (w : WorldKey) (J : ℤ) (u : ℝ) :
    |(Links.coordinates I w (walkPoint (Links.wall I w J ω) u)).2 -
        (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))).2 -
        (Links.wall I w J ω).1.2 u| ≤ (I.plan.g.s : ℝ) / 1000 ∧
      |(Links.coordinates I w (walkPoint (Links.wall I w J ω) u)).1 -
        (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))).1| ≤
        (1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000) := by
  have hs : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have hfr := frame_copyDirection_wall I w J
  set V := I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) u -
      toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω)) -
    (Links.wall I w J ω).1.2 u • Recipes.Integrator.copyDirection I (Gauges.wallCopy I w J)) with hV
  have hnorm := hT w J u
  have hc (i : Fin 2) : |V i| ≤ (I.plan.g.s : ℝ) / 1000 :=
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm V i).trans hnorm
  have hVe (i : Fin 2) : V i = I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (Links.wall I w J ω) u -
        toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))) i -
      (Links.wall I w J ω).1.2 u *
        I.plan.g.frame (Recipes.Integrator.copyDirection I (Gauges.wallCopy I w J)) i := by
    rw [hV, map_sub, map_smul I.plan.g.frame ((Links.wall I w J ω).1.2 u), Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  obtain ⟨h1, h2⟩ := coordinates_sub I w (walkPoint (Links.wall I w J ω) u)
    (toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))
  have ht := hc (Gauges.transverse (Gauges.orientation w))
  have ho := hc (Gauges.orientation w)
  rw [hVe, hfr.1, mul_one] at ht
  rw [hVe, hfr.2] at ho
  constructor
  · rw [h2]
    exact ht
  · rw [h1]
    have he : I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) u -
          toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))) (Gauges.orientation w) -
        (I.plan.g.s : ℝ) * I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) u -
          toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω)))
            (Gauges.transverse (Gauges.orientation w)) =
        (I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) u -
          toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))) (Gauges.orientation w) -
          (Links.wall I w J ω).1.2 u * (I.plan.g.s : ℝ)) -
        (I.plan.g.s : ℝ) * (I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) u -
          toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω)))
            (Gauges.transverse (Gauges.orientation w)) - (Links.wall I w J ω).1.2 u) := by ring
    rw [he]
    calc _ ≤ |_| + |(I.plan.g.s : ℝ) * _| := abs_sub _ _
      _ ≤ (I.plan.g.s : ℝ) / 1000 + (I.plan.g.s : ℝ) * ((I.plan.g.s : ℝ) / 1000) := by
          rw [abs_mul, abs_of_nonneg hs]
          exact add_le_add ho (mul_le_mul_of_nonneg_left ht hs)
      _ = _ := by ring

/-- **Window retention.** A wall occurrence inside the band is inside the clock window. -/
theorem window_of_band (w : WorldKey) (J : ℤ) (row u : ℝ)
    (hb : |(Links.coordinates I w (walkPoint (Links.wall I w J ω) u)).2 - row| ≤
      (I.plan.g.s : ℝ) / 50) :
    |(Links.wall I w J ω).1.2 u - (Links.wall I w J ω).1.2 (Links.center I w J row ω)| ≤
      (I.plan.g.s : ℝ) / 25 := by
  have hs : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have h := (track_components I ω hT w J u).1
  have hc : (Links.wall I w J ω).1.2 (Links.center I w J row ω) = row -
      (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w J) ω))).2 :=
    P1.clock_cutParameter _ _
  rw [hc]
  have h1 := abs_le.mp h
  have h2 := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

end Track

theorem norm_sub_le_of_mem_segment {u v : ℤ × ℤ} (huv : grid.Adj u v) {x y : Plane}
    (hx : x ∈ segment ℝ (toPlane u) (toPlane v)) (hy : y ∈ segment ℝ (toPlane u) (toPlane v)) :
    ‖y - x‖ ≤ 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hy
  have he : c • toPlane u + d • toPlane v - (a • toPlane u + b • toPlane v) =
      (d - b) • (toPlane v - toPlane u) := by
    have hc' : c = 1 - d := by linarith
    have ha' : a = 1 - b := by linarith
    rw [hc', ha']
    module
  rw [he, norm_smul, Roads.norm_toPlane_sub_of_adj huv, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Separation of the two walls of a link.** -/
theorem walls_separated (I : Run P p S) (hI : Closure.Improvement.Side I) (ω : I.Ω)
    (hT : WallsTrack I ω) (w : WorldKey) (j : ℤ) (a b : ℝ) (u v : ℤ × ℤ) (huv : grid.Adj u v)
    (hx : walkPoint (Links.wall I w j ω) a ∈ segment ℝ (toPlane u) (toPlane v)) :
    walkPoint (Links.wall I w (j + 1) ω) b ∉ segment ℝ (toPlane u) (toPlane v) := by
  intro hy
  have hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := hI.phase_divisor
  have hs : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hs4 : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hn : (0 : ℝ) < I.n := by exact_mod_cast I.n.pos
  have hx1 := (track_components I ω hT w j a).2
  have hy1 := (track_components I ω hT w (j + 1) b).2
  rw [coord1_displacement_wall I hdiv] at hx1 hy1
  -- the two points are within one lattice edge
  have hd := norm_sub_le_of_mem_segment huv hx hy
  obtain ⟨hc1, -⟩ := coordinates_sub I w (walkPoint (Links.wall I w (j + 1) ω) b)
    (walkPoint (Links.wall I w j ω) a)
  set Y := I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w (j + 1) ω) b -
    walkPoint (Links.wall I w j ω) a)) with hY
  have hYn : ‖Y‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
    calc ‖Y‖ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ *
          ‖(1 / (I.n : ℝ)) • (walkPoint (Links.wall I w (j + 1) ω) b -
            walkPoint (Links.wall I w j ω) a)‖ :=
          (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _
      _ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * (1 / (I.n : ℝ)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (mul_le_of_le_one_right (by positivity) hd)
      _ = ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) := by ring
      _ ≤ (I.plan.g.s : ℝ) / 1000 := hI.fine
  have hYo := (Real.norm_eq_abs _ ▸ norm_le_pi_norm Y (Gauges.orientation w)).trans hYn
  have hYt := (Real.norm_eq_abs _ ▸ norm_le_pi_norm Y
    (Gauges.transverse (Gauges.orientation w))).trans hYn
  have hdiff : |(Links.coordinates I w (walkPoint (Links.wall I w (j + 1) ω) b)).1 -
      (Links.coordinates I w (walkPoint (Links.wall I w j ω) a)).1| ≤
      (1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000) := by
    rw [hc1]
    calc _ ≤ |Y (Gauges.orientation w)| + |(I.plan.g.s : ℝ) *
          Y (Gauges.transverse (Gauges.orientation w))| := abs_sub _ _
      _ ≤ (I.plan.g.s : ℝ) / 1000 + (I.plan.g.s : ℝ) * ((I.plan.g.s : ℝ) / 1000) := by
          rw [abs_mul, abs_of_pos hs]
          exact add_le_add hYo (mul_le_mul_of_nonneg_left hYt hs.le)
      _ = _ := by ring
  have h1 := abs_le.mp hx1
  have h2 := abs_le.mp hy1
  have h3 := abs_le.mp hdiff
  push_cast at h1 h2
  nlinarith

/-! ### The phased cost of a crossing -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phased cost minus the crossing-dependent part. -/
def linkConst (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  P2.signedOccurrencePrimitive I.f.h (Gauges.environment I w ω) (Links.wall I w (j + 1) ω)
      (Links.center I w (j + 1) row ω) -
    P2.signedOccurrencePrimitive I.f.h (Gauges.environment I w ω) (Links.wall I w j ω)
      (Links.center I w j row ω) +
    centerGauges hPF hp hMoment hμ I w j row ω

theorem phasedCost_formula (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c =
      roadCost (Gauges.environment I w ω) (Links.wall I w j ω) c.leftOccurrence +
        (metricGraphWalkCost (Gauges.environment I w ω) c.path : ℝ) -
        roadCost (Gauges.environment I w ω) (Links.wall I w (j + 1) ω) c.rightOccurrence +
        linkConst hPF hp hMoment hμ I w j row ω := by
  unfold Closure.Improvement.phasedCost linkConst centerGauges P2.rawOccurrenceCost
    P2.signedOccurrencePrimitive roadCost
  rw [map_sub]
  ring

theorem phasedCost_eq_cost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c =
      Links.cost hPF hp hMoment hμ I w j row ω c +
        (centerGauges hPF hp hMoment hμ I w j row ω -
          (Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
            Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
              (Links.center I w (j + 1) row ω))) := by
  unfold Closure.Improvement.phasedCost Links.cost centerGauges
  ring

/-- A crossing class with a crossing of minimal phased cost. -/
theorem exists_phased_minimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ c : Links.Crossing I w j row ω,
      (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal =
        Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c ∧
      ∀ d : Links.Crossing I w j row ω, Closure.Improvement.phasedCost hPF hp hMoment hμ I w j
        row ω c ≤ Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω d := by
  obtain ⟨c, -, hmin⟩ :=
    Recipes.Integrator.LinkCoding.exists_minimum hPF hp hMoment hμ I w j row ω hne
  have hmin' : ∀ d, Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c ≤
      Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω d := by
    intro d
    rw [phasedCost_eq_cost, phasedCost_eq_cost]
    linarith [hmin d]
  refine ⟨c, ?_, hmin'⟩
  have hinf : Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω =
      (Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c : EReal) :=
    le_antisymm (iInf_le _ c) (le_iInf fun d => EReal.coe_le_coe_iff.mpr (hmin' d))
  rw [hinf, EReal.toReal_coe]

end Gauged

/-! ### A crossing on a sub-walk -/

theorem crossing_of_subwalk (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hT : WallsTrack I ω) (d : Links.Crossing I w j row ω) (a b : ℤ)
    (q : MetricGraphWalk (Roads.walkPointGraph (Links.wall I w j ω) a)
      (Roads.walkPointGraph (Links.wall I w (j + 1) ω) b))
    (hsub : (MetricGraph.support q).Sublist (MetricGraph.support d.path)) :
    ∃ c : Links.Crossing I w j row ω, c.leftOccurrence = a ∧ c.rightOccurrence = b ∧
      Links.segments c.path = Links.segments q := by
  have hpointsub : (Recipes.Integrator.LinkCoding.pointSupport q).Sublist
      (Recipes.Integrator.LinkCoding.pointSupport d.path) := hsub.map Subtype.val
  have hregion : ∀ x ∈ Recipes.Integrator.LinkCoding.pointSupport q,
      x ∈ Recipes.Integrator.LinkCoding.crossingRegion I w j row :=
    fun x hx => Recipes.Integrator.LinkCoding.pointSupport_mem_crossingRegion d x
      (hpointsub.subset hx)
  have hpair := (Recipes.Integrator.LinkCoding.pairwise_pointSupport_of_drawdown
    (fun x => (Links.coordinates I w x).1) ((I.plan.g.s : ℝ) / 20) d.path d.drawdown).sublist
    hpointsub
  have hback : 0 ≤ (I.plan.g.s : ℝ) / 20 :=
    le_of_lt (div_pos (by exact_mod_cast I.plan.g.s_pos) (by norm_num))
  have hdraw := Recipes.Integrator.LinkCoding.drawdown_of_pairwise_pointSupport
    (fun x => (Links.coordinates I w x).1) hback
    (fun a b θ => congrArg Prod.fst
      (Recipes.Integrator.LinkCoding.coordinates_segmentPoint I w a b θ)) q hpair
  have hx := hregion _ (Recipes.Integrator.LinkCoding.start_mem_pointSupport q)
  have hy : walkPoint (Links.wall I w (j + 1) ω) (b : ℝ) ∈
      Recipes.Integrator.LinkCoding.crossingRegion I w j row :=
    hregion _ (List.mem_map.mpr ⟨_, MetricGraph.end_mem_support q, rfl⟩)
  have hstart := Recipes.Integrator.LinkCoding.start_drawdown_pointSupport
    (fun x => (Links.coordinates I w x).1) hback q hpair
  refine ⟨{
    leftOccurrence := a
    rightOccurrence := b
    left_window := window_of_band I ω hT w j row a hx.1
    right_window := window_of_band I ω hT w (j + 1) row b hy.1
    path := q
    endpoint_band := by
      intro x hx'
      rcases hx' with rfl | hx'
      · exact hx.1
      · rw [mem_singleton_iff.mp hx']
        exact hy.1
    endpoint_strip := by
      intro x hx'
      rcases hx' with rfl | hx'
      · exact hx.2
      · rw [mem_singleton_iff.mp hx']
        exact hy.2
    endpoint_drawdown := hstart _ (List.mem_map.mpr ⟨_, MetricGraph.end_mem_support q, rfl⟩)
    band := fun i θ => (Recipes.Integrator.LinkCoding.segmentPoint_mem_crossingRegion I w j row
      (hregion _ (Recipes.Integrator.LinkCoding.segment_endpoints_mem_pointSupport q i).1)
      (hregion _ (Recipes.Integrator.LinkCoding.segment_endpoints_mem_pointSupport q i).2) θ).1
    strip := fun i θ => (Recipes.Integrator.LinkCoding.segmentPoint_mem_crossingRegion I w j row
      (hregion _ (Recipes.Integrator.LinkCoding.segment_endpoints_mem_pointSupport q i).1)
      (hregion _ (Recipes.Integrator.LinkCoding.segment_endpoints_mem_pointSupport q i).2) θ).2
    drawdown := hdraw }, rfl, rfl, rfl⟩

/-! ### Assembly -/

section Main

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem vertexCost_ge_minimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c₀ : Links.Crossing I w j row ω)
    (hmin : ∀ d : Links.Crossing I w j row ω, Closure.Improvement.phasedCost hPF hp hMoment hμ I w
      j row ω c₀ ≤ Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω d)
    (κ : Closure.Output.RelCode) (h : Closure.Output.VertexEligible I w j row ω κ) :
    Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c₀ ≤
      Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ := by
  unfold Closure.Output.vertexCost
  rw [dite_eq_left h]
  exact hmin _

/-- The vertex-ended attainment at one world point with tracking walls. -/
theorem vertexLink_at (I : Run P p S) (hI : Closure.Improvement.Side I) (ω : I.Ω)
    (hT : WallsTrack I ω) (w : WorldKey) (j : ℤ) (row : ℝ)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
      Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ =
        (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal := by
  obtain ⟨c₀, hinf, hmin⟩ := exists_phased_minimum hPF hp hMoment hμ I w j row ω hne
  obtain ⟨d, -, -, hnd, hdcost, hdv⟩ :=
    Recipes.Integrator.LinkCoding.exists_reduced_crossing hPF hp hMoment hμ I w j row ω c₀
  have hd_le : Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω d ≤
      Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c₀ := by
    rw [phasedCost_eq_cost, phasedCost_eq_cost]
    linarith
  -- trim both ends onto wall vertices
  obtain ⟨a', rest, hsub1, hv1, hc1⟩ := trim_start (Gauges.environment I w ω)
    (Links.wall I w j ω) d.leftOccurrence rfl d.path hnd (fun z hz => hdv z hz)
    (Or.inr fun u v huv hx hy => walls_separated I hI ω hT w j d.leftOccurrence
      d.rightOccurrence u v huv hx hy)
  have hnd1 := hsub1.nodup hnd
  obtain ⟨b', mid, hsub2, hv2, hc2⟩ := trim_end (Gauges.environment I w ω)
    (Links.wall I w (j + 1) ω) d.rightOccurrence rfl rest hnd1 hv1
    ⟨(Links.wall I w j ω).1.1 a', Roads.walkPoint_int _ a'⟩
  obtain ⟨q, hseg, hqcost⟩ := exists_latticeWalk (Gauges.environment I w ω) mid
    (hsub2.nodup hnd1) hv2 (u := (Links.wall I w j ω).1.1 a')
    (v := (Links.wall I w (j + 1) ω).1.1 b') (Roads.walkPoint_int _ a')
    (Roads.walkPoint_int _ b')
  obtain ⟨c', hcl, hcr, hcseg⟩ := crossing_of_subwalk I w j row ω hT d a' b' mid
    (hsub2.trans hsub1)
  have hcq : (metricGraphWalkCost (Gauges.environment I w ω) c'.path : ℝ) =
      (walkCost (Gauges.environment I w ω) q : ℝ) := by
    rw [walkCost_of_segments _ _ q (hcseg.trans hseg)]
  have hc'_le : Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c' ≤
      Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω d := by
    rw [phasedCost_formula, phasedCost_formula, hcq, ← hqcost, hcl, hcr]
    linarith
  -- the relative code of the vertex-ended crossing
  set κ' : Closure.Output.RelCode := (a' - Closure.Output.leftBase I w j row ω,
    b' - Closure.Output.rightBase I w j row ω,
    q.support.map (· - Closure.Output.baseVertex I w j row ω)) with hκ'
  have habs : Closure.Output.absCode I w j row ω κ' = (a', b', q.support) := by
    simp only [hκ', Closure.Output.absCode, add_sub_cancel, List.map_map]
    congr 2
    conv_rhs => rw [← List.map_id q.support]
    congr 1
    funext v
    simp
  have helig : Closure.Output.VertexEligible I w j row ω κ' := by
    unfold Closure.Output.VertexEligible
    rw [habs]
    exact ⟨q, c', rfl, hcl, hcr, hcseg.trans hseg⟩
  have hcost' : Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ' =
      Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c' := by
    rw [vertexCost_eq hPF hp hMoment hμ I w j row ω κ' helig]
    unfold reducedCost centerGauges Closure.Improvement.phasedCost
    rw [hcq, habs, Recipes.Primary.walkCost_eq_listCost, hcl, hcr]
    ring
  have hlow := vertexCost_ge_minimum hPF hp hMoment hμ I w j row ω c₀ hmin
  have hκ'_le : Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ' ≤
      Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c₀ := by
    rw [hcost']
    exact hc'_le.trans hd_le
  have hsome := Recipes.Output.firstMinimum_isSome
    (eligible := Closure.Output.VertexEligible I w j row ω)
    (cost := Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω)
    ⟨κ', helig, fun k hk => hκ'_le.trans (hlow k hk)⟩
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨κ, hκ, ?_⟩
  obtain ⟨hκe, hκmin⟩ := Recipes.Output.firstMinimum_some hκ
  rw [hinf]
  exact le_antisymm ((hκmin κ' helig).trans hκ'_le) (hlow κ hκe)

/-- **The link infimum is attained by a vertex-ended crossing.** -/
theorem vertexLinks_ae
    (hI23 : ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
      ∀ᵐ ω ∂I.Q F, ∀ w j row, Closure.Improvement.UsedLink I w j row →
        Nonempty (Links.Crossing I w j row ω))
    (I : Run P p S) (hI : Closure.Improvement.Side I) :
    ∀ᵐ ω ∂I.Q F, ∀ w j row, Closure.Improvement.UsedLink I w j row →
      ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ =
          (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal := by
  filter_upwards [hI23 S I hI, ae_wallsTrack hPF I] with ω hne hT w j row hu
  exact vertexLink_at hPF hp hMoment hμ I hI ω hT w j row (hne w j row hu)

end Main

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
