/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CommonGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Periods
import Mathlib.Tactic

/-! # The common route misses the conditioning window

The preserved copy runs along the orientation `o` of its world, so moving its marked cut back by
`L₀ = 4R′` periods moves its registration by exactly `(−L₀, 0)` in every offset mesh
(`registration_sub_periods`). The route vertices are therefore
* the earlier anchor `t = x − (4R′, 0)`,
* the corner `(t.1, x.2 + 4R′)`,
* the reference index `q = x + (4R′, 4R′)`,

where `x` is the center of the conditioning square of radius `R′`. Each of the five trip boxes,
padded by `H + 3`, lies either in the columns `≤ x.1 − 4R′ + H + 3` (the first three) or in the
rows `≥ x.2 + 4R′ − H − 3` (the last two). Both are beyond the square, since
`R′ = 8(H+3) + 20 > (H + 3)/3` (`commonRoute_support_disjoint_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem meshPoint_add_zsmul_periods (I : Run P p S) (w : WorldKey) (x : Plane) (t : ℤ) :
    Gauges.meshPoint I w (x + toPlane (t • I.periods (Gauges.orientation w))) =
      ((Gauges.meshPoint I w x).1 + t, (Gauges.meshPoint I w x).2) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hp : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (t • I.periods (Gauges.orientation w))) =
      (t : ℝ) • Pi.single (Gauges.orientation w) 1 := by
    rw [R418.toPlane_zsmul, PilotPrimary.toPlane_periods, smul_smul, smul_smul, map_smul,
      PilotPrimary.abFrame_improvedDirection]
    congr 1
    field_simp
  have hx : x + toPlane (t • I.periods (Gauges.orientation w)) - toPlane (Gauges.origin w) =
      (x - toPlane (Gauges.origin w)) + toPlane (t • I.periods (Gauges.orientation w)) := by abel
  simp only [Gauges.meshPoint, hx, smul_add, map_add, hp, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (PilotPrimary.transverse_ne_self _), smul_eq_mul,
    mul_one, mul_zero, add_zero]

/-- **Registrations of cuts `L` periods apart** along a copy running in its world's orientation. -/
theorem registration_sub_periods (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (hc : Gauges.copyOrientation I c = Gauges.orientation w)
    (k L : ℤ) :
    Gauges.registration I a (w, c, k - L, 0) = Gauges.registration I a (w, c, k, 0) - (L, 0) := by
  have hnp : Gauges.nominalPoint I (w, c, k - L, 0) =
      Gauges.nominalPoint I (w, c, k, 0) + toPlane ((-L) • I.periods (Gauges.orientation w)) := by
    unfold Gauges.nominalPoint
    simp only
    rw [hc, ← R418.toPlane_add, sub_eq_add_neg, add_smul, add_assoc]
  unfold Gauges.registration
  simp only [labelWorld]
  rw [hnp, meshPoint_add_zsmul_periods]
  apply Prod.ext
  · simp only [Prod.fst_sub]
    rw [← Int.ceil_sub_intCast]
    congr 1
    push_cast
    ring
  · simp only [Prod.snd_sub, sub_zero]

theorem copyOrientation_preservedCopy (I : Run P p S) (o b : Fin 2) :
    Gauges.copyOrientation I (preservedCopy I o b) = o := by
  unfold preservedCopy
  split_ifs
  · exact PilotPrimary.copyOrientation_baselineCopy I o
  · exact PilotPrimary.copyOrientation_spareCopy I o

/-- **The five padded trips of the common route miss the conditioning square.** -/
theorem commonRoute_support_disjoint_of (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (hw : Gauges.orientation w = o) (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5) :
    Disjoint (commonRouteSupport I w o b a k j)
      (commonSpatialWindow I w (preservedCopy I o b) a k) := by
  have ht : commonRouteStart I w o b a k =
      Gauges.registration I a (w, preservedCopy I o b, k, 0) - ((commonLag I : ℤ), 0) :=
    registration_sub_periods I a w (preservedCopy I o b)
      (by rw [copyOrientation_preservedCopy, hw]) k _
  have hR : (commonLag I : ℤ) = 4 * (phasedRadius I : ℤ) := by
    unfold commonLag
    push_cast
    ring
  have hRH : (phasedRadius I : ℤ) = 8 * ((I.plan.H : ℤ) + 3) + 20 := by
    unfold phasedRadius
    push_cast
    ring
  rw [Set.disjoint_left]
  intro i hi hwin
  obtain ⟨hbox, -⟩ := hi
  obtain ⟨hsq, -⟩ := hwin
  simp only [Fields.square, Set.mem_ofPred_eq] at hsq
  obtain ⟨hs1, hs2⟩ := hsq
  rw [abs_le] at hs1 hs2
  set x := Gauges.registration I a (w, preservedCopy I o b, k, 0) with hx
  simp only [Set.mem_ofPred_eq] at hbox
  have hq : commonRouteEnd I w o b a k =
      x + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) := rfl
  fin_cases j <;>
    simp only [commonRouteVertex, ht, hq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, sub_zero, min_self, max_self] at hbox <;>
    omega

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
