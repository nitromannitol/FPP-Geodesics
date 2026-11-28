/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRoutes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Crossings
import Mathlib.Tactic

/-! # Vertical deviation of the points of the aligned routes (helper for U9c)

The vertical deviation of a point in the frame of direction `o` is `F₁ − s F₀` of its scaled
position (`vlin`, `vdev`). It vanishes on `A`, equals `1 − s²` on `B`, and is at most twice the
frame norm (`abs_vlin_le`). With `r = s/1000`:
* a road tracked at height `h` along `A` has vertices within `2r` of `(1 − s²) h`
  (`vdev_road`): `h = 0` for the baseline and `h = 10 s` for the spare baseline;
* a tracked wall vertex at clock `t` is within `2r` of `(1 − s²)(θ − j s + t)` (`vdev_wall`), so
  along a forward wall portion the deviation lies between its first and last values up to `4r`
  (`vdev_wall_portion`);
* in the link coordinates `(x, y)` of a world started at `i • period` the deviation is
  `(1 − s²) y − s x` (`vlin_coordinates`), so the band and strip of a selected link of row `y`
  and column `c` keep its vertices within `[(1 − s²)(y − s c) − 11s/10, (1 − s²)(y − s c) + s/10]`
  (`vdev_selectedLink`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- `F₁ − s F₀` in the frame of direction `o`. -/
def vlin (I : Run P p S) (o : Fin 2) (Y : Plane) : ℝ :=
  (Recipes.Primary.geometry I o).frame Y 1 -
    Recipes.Primary.slope I * (Recipes.Primary.geometry I o).frame Y 0

/-- The vertical deviation of a lattice point (of its scaled position). -/
def vdev (I : Run P p S) (o : Fin 2) (v : ℤ × ℤ) : ℝ :=
  vlin I o ((1 / (I.n : ℝ)) • toPlane v)

theorem vlin_add (I : Run P p S) (o : Fin 2) (Y Z : Plane) :
    vlin I o (Y + Z) = vlin I o Y + vlin I o Z := by
  simp only [vlin, map_add, Pi.add_apply]
  ring

theorem vlin_sub (I : Run P p S) (o : Fin 2) (Y Z : Plane) :
    vlin I o (Y - Z) = vlin I o Y - vlin I o Z := by
  simp only [vlin, map_sub, Pi.sub_apply]
  ring

theorem vlin_smul (I : Run P p S) (o : Fin 2) (c : ℝ) (Y : Plane) :
    vlin I o (c • Y) = c * vlin I o Y := by
  simp only [vlin, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem vlin_directionA (I : Run P p S) (o : Fin 2) :
    vlin I o (Roads.directionA (Recipes.Primary.geometry I o)) = 0 := by
  unfold vlin
  rw [Roads.frame_directionA, Recipes.Primary.geometry_s_real]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
  ring

theorem vlin_directionB (I : Run P p S) (o : Fin 2) :
    vlin I o (Roads.directionB (Recipes.Primary.geometry I o)) =
      1 - Recipes.Primary.slope I ^ 2 := by
  unfold vlin
  rw [Roads.frame_directionB, Recipes.Primary.geometry_s_real]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
  ring

theorem vlin_slopedBaseline (I : Run P p S) (o : Fin 2) :
    vlin I o ((slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1)) =
      -(Recipes.Primary.slope I * (1 - Recipes.Primary.slope I ^ 2)) := by
  have h := slopedFrame_symm_baseline (Recipes.Primary.geometry I o)
  rw [slopedFrame_symm_vertical, Recipes.Primary.geometry_s_real] at h
  rw [eq_sub_of_add_eq h, vlin_sub, vlin_smul, vlin_directionA, vlin_directionB]
  ring

theorem abs_vlin_le (I : Run P p S) (o : Fin 2) (Y : Plane) :
    |vlin I o Y| ≤ 2 * ‖(Recipes.Primary.geometry I o).frame Y‖ := by
  have h0 := norm_le_pi_norm ((Recipes.Primary.geometry I o).frame Y) 0
  have h1 := norm_le_pi_norm ((Recipes.Primary.geometry I o).frame Y) 1
  rw [Real.norm_eq_abs] at h0 h1
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have hs := Recipes.Primary.slope_nonneg I
  have hs1 := Recipes.Primary.slope_lt_quarter I
  have hN := norm_nonneg ((Recipes.Primary.geometry I o).frame Y)
  have m1 : -(Recipes.Primary.slope I * ‖(Recipes.Primary.geometry I o).frame Y‖) ≤
      Recipes.Primary.slope I * (Recipes.Primary.geometry I o).frame Y 0 := by
    have := mul_le_mul_of_nonneg_left a0.1 hs
    rwa [mul_neg] at this
  have m2 := mul_le_mul_of_nonneg_left a0.2 hs
  have m3 : Recipes.Primary.slope I * ‖(Recipes.Primary.geometry I o).frame Y‖ ≤
      ‖(Recipes.Primary.geometry I o).frame Y‖ := mul_le_of_le_one_left hN (by linarith)
  unfold vlin
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2]

/-- A point within `ρ` of `c A + h B` deviates from `(1 − s²) h` by at most `2ρ`. -/
theorem vlin_near (I : Run P p S) (o : Fin 2) (Y : Plane) (c h ρ : ℝ)
    (hY : ‖(Recipes.Primary.geometry I o).frame (Y -
      (c • Roads.directionA (Recipes.Primary.geometry I o) +
        h • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ ρ) :
    |vlin I o Y - (1 - Recipes.Primary.slope I ^ 2) * h| ≤ 2 * ρ := by
  have e := abs_vlin_le I o (Y - (c • Roads.directionA (Recipes.Primary.geometry I o) +
    h • Roads.directionB (Recipes.Primary.geometry I o)))
  rw [vlin_sub, vlin_add, vlin_smul, vlin_smul, vlin_directionA, vlin_directionB] at e
  have he : vlin I o Y - (c * 0 + h * (1 - Recipes.Primary.slope I ^ 2)) =
      vlin I o Y - (1 - Recipes.Primary.slope I ^ 2) * h := by ring
  rw [he] at e
  linarith

/-- **Road vertices.** A road tracked at height `h` along `A` has vertices within `2r` of
`(1 − s²) h`. -/
theorem vdev_road (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk) (h : ℝ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        h • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ Recipes.Primary.slope I / 1000)
    (m : ℤ) :
    |vdev I o (R.1.1 m) - (1 - Recipes.Primary.slope I ^ 2) * h| ≤
      2 * (Recipes.Primary.slope I / 1000) := by
  have e := vlin_near I o _ _ h _ (hR m)
  rw [P1.walkPoint_int] at e
  exact e

/-- **Baseline vertices** deviate by at most `2r`. -/
theorem vdev_baseline (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o))‖ ≤
        Recipes.Primary.slope I / 1000)
    (m : ℤ) : |vdev I o (R.1.1 m)| ≤ 2 * (Recipes.Primary.slope I / 1000) := by
  have e := vdev_road I o R 0 (fun u => by rw [zero_smul, add_zero]; exact hR u) m
  rwa [mul_zero, sub_zero] at e

/-- **Wall vertices.** A tracked wall vertex at clock `t` is within `2r` of
`(1 − s²)(θ − j s + t)`. -/
theorem vdev_wall (I : Run P p S) (o : Fin 2) (W : ParametrizedWalk) (j : ℤ) (θ : ℝ)
    (hW : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint W u -
      ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        θ • Roads.directionB (Recipes.Primary.geometry I o) +
        W.1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000)
    (m : ℤ) :
    |vdev I o (W.1.1 m) - (1 - Recipes.Primary.slope I ^ 2) *
        (θ - j * Recipes.Primary.slope I + W.1.2 m)| ≤ 2 * (Recipes.Primary.slope I / 1000) := by
  have e := abs_vlin_le I o ((1 / (I.n : ℝ)) • walkPoint W m -
    ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
      θ • Roads.directionB (Recipes.Primary.geometry I o) +
      W.1.2 m • Roads.directionB (Recipes.Primary.geometry I o)))
  have hh := hW m
  rw [vlin_sub, vlin_add, vlin_add, vlin_smul I o (j : ℝ), vlin_smul I o θ,
    vlin_smul I o (W.1.2 m), vlin_slopedBaseline, vlin_directionB, P1.walkPoint_int] at e
  rw [P1.walkPoint_int] at hh
  have key : (j : ℝ) * -(Recipes.Primary.slope I * (1 - Recipes.Primary.slope I ^ 2)) +
      θ * (1 - Recipes.Primary.slope I ^ 2) + W.1.2 m * (1 - Recipes.Primary.slope I ^ 2) =
      (1 - Recipes.Primary.slope I ^ 2) * (θ - j * Recipes.Primary.slope I + W.1.2 m) := by ring
  rw [key] at e
  unfold vdev
  linarith

/-- **Forward wall portions.** Between two occurrences of a tracked wall the deviation lies
between its two end values, up to `4r`. -/
theorem vdev_wall_portion (I : Run P p S) (o : Fin 2) (W : ParametrizedWalk) (j : ℤ) (θ : ℝ)
    (hW : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint W u -
      ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        θ • Roads.directionB (Recipes.Primary.geometry I o) +
        W.1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000)
    {x m y : ℤ} (hxm : x ≤ m) (hmy : m ≤ y) :
    vdev I o (W.1.1 x) - 4 * (Recipes.Primary.slope I / 1000) ≤ vdev I o (W.1.1 m) ∧
      vdev I o (W.1.1 m) ≤ vdev I o (W.1.1 y) + 4 * (Recipes.Primary.slope I / 1000) := by
  have ex := abs_le.mp (vdev_wall I o W j θ hW x)
  have em := abs_le.mp (vdev_wall I o W j θ hW m)
  have ey := abs_le.mp (vdev_wall I o W j θ hW y)
  have c1 : W.1.2 x ≤ W.1.2 m := W.2.2.1 (by exact_mod_cast hxm)
  have c2 : W.1.2 m ≤ W.1.2 y := W.2.2.1 (by exact_mod_cast hmy)
  have hs := Recipes.Primary.slope_nonneg I
  have hs1 := Recipes.Primary.slope_lt_quarter I
  have hd : 0 ≤ 1 - Recipes.Primary.slope I ^ 2 := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left c1 hd
  have k2 := mul_le_mul_of_nonneg_left c2 hd
  constructor <;> nlinarith

/-- In the link coordinates of a world started at `i • period`, the deviation is
`(1 − s²) y − s x`. -/
theorem vlin_coordinates (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) (X : Plane) :
    vlin I o ((1 / (I.n : ℝ)) • X) =
      (1 - (I.plan.g.s : ℝ) ^ 2) *
          (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).2 -
        (I.plan.g.s : ℝ) * (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).1 := by
  obtain ⟨h1, h2⟩ := PilotPrimary.coordinates_worldKey I kind o i' X
  rw [h1, h2]
  unfold vlin
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  rw [hsl]
  ring

/-- Points in the band and strip of a link at row `y`, column `c`. -/
theorem vlin_link_point (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) (row c : ℝ)
    (X : Plane)
    (hband : |(Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).2 - row| ≤
      (I.plan.g.s : ℝ) / 50)
    (hstrip : c * (1 - (I.plan.g.s : ℝ) ^ 2) - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).1 ∧
      (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).1 ≤
        (c + 1) * (1 - (I.plan.g.s : ℝ) ^ 2) + (I.plan.g.s : ℝ) / 20) :
    (1 - (I.plan.g.s : ℝ) ^ 2) * (row - (I.plan.g.s : ℝ) * c) - 11 / 10 * (I.plan.g.s : ℝ) ≤
        vlin I o ((1 / (I.n : ℝ)) • X) ∧
      vlin I o ((1 / (I.n : ℝ)) • X) ≤
        (1 - (I.plan.g.s : ℝ) ^ 2) * (row - (I.plan.g.s : ℝ) * c) + (I.plan.g.s : ℝ) / 10 := by
  rw [vlin_coordinates I kind o i' X]
  generalize (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).2 = y
    at hband ⊢
  generalize (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) X).1 = x
    at hstrip ⊢
  have hs : (0 : ℝ) < (I.plan.g.s : ℝ) := by exact_mod_cast I.plan.g.s_pos
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := geometry_s_lt_real I.plan.g
  have hd : 0 ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hd1 : 1 - (I.plan.g.s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hb := abs_le.mp hband
  have k1 := mul_le_mul_of_nonneg_left hb.1 hd
  have k2 := mul_le_mul_of_nonneg_left hb.2 hd
  have k3 := mul_le_mul_of_nonneg_left hstrip.1 hs.le
  have k4 := mul_le_mul_of_nonneg_left hstrip.2 hs.le
  have k5 : (1 - (I.plan.g.s : ℝ) ^ 2) * ((I.plan.g.s : ℝ) / 50) ≤ (I.plan.g.s : ℝ) / 50 :=
    mul_le_of_le_one_left (by positivity) hd1
  have k6 : (I.plan.g.s : ℝ) * (1 - (I.plan.g.s : ℝ) ^ 2) ≤ (I.plan.g.s : ℝ) :=
    mul_le_of_le_one_right hs.le hd1
  have k7 : (I.plan.g.s : ℝ) * ((I.plan.g.s : ℝ) / 20) ≤ (I.plan.g.s : ℝ) / 80 := by nlinarith
  constructor <;> nlinarith

/-- **Selected link vertices.** Every vertex of a selected link of the world started at
`i • period`, at wall `J` and row `y`, deviates by `(1 − s²)(y − s (J − i)) + [−11s/10, s/10]`. -/
theorem vdev_selectedLink {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hμ : IsShapeNorm P μ) (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' J : ℤ)
    (row : ℝ) (ω : I.Ω)
    (hcol : Links.columnCoordinate I (Gauges.worldKey kind o (i' • I.periods o)) J =
      (J : ℝ) - i')
    {a b : ℤ} {q : SIPath}
    (hq : Closure.Output.selectedLink hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i' • I.periods o)) J row ω = some ((a, b), q)) :
    ∀ v ∈ q.walk.support,
      (1 - (I.plan.g.s : ℝ) ^ 2) * (row - (I.plan.g.s : ℝ) * ((J : ℝ) - i')) -
          11 / 10 * (I.plan.g.s : ℝ) ≤ vdev I o v ∧
        vdev I o v ≤
          (1 - (I.plan.g.s : ℝ) ^ 2) * (row - (I.plan.g.s : ℝ) * ((J : ℝ) - i')) +
            (I.plan.g.s : ℝ) / 10 := by
  unfold Closure.Output.selectedLink at hq
  obtain ⟨κ, -, hκ⟩ := Option.bind_eq_some_iff.mp hq
  split_ifs at hκ with hel
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hκ)
  obtain ⟨c, -, -, hcr, hseg⟩ := hel.choose_spec
  intro v hv
  rw [← hcol]
  obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  rcases lt_or_eq_of_le hk with hk | hk
  · obtain ⟨k', hk'⟩ := PilotPrimary.crossing_point I _ J row ω c hel.choose hseg ⟨k, hk⟩ 0
    rw [PilotPrimary.finiteWalkPoint_zero] at hk'
    unfold vdev
    rw [← hk']
    exact vlin_link_point I kind o i' row _ _ (c.band k' 0) (c.strip k' 0)
  · have hend : toPlane (hel.choose.getVert k) =
        walkPoint (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) (J + 1) ω)
          c.rightOccurrence := by
      rw [hk, SimpleGraph.Walk.getVert_length, hcr, P1.walkPoint_int]
    unfold vdev
    rw [hend]
    exact vlin_link_point I kind o i' row _ _ (c.endpoint_band _ (by simp))
      (c.endpoint_strip _ (by simp))

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
