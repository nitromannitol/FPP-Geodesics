/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.ExteriorWindows
public import AhlbergHoffman.Strict.R415.Closure.Defs.Corridors
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Digital
import Mathlib.Tactic

/-! # Cell coordinates of tracked roads

The cell of a lattice point `v` is read from its source-frame coordinates
`cellCoord v = sourceFrame I o (v/n)`. These coordinates are `1/50`-Lipschitz along grid edges
(`hfine`), and they are at most twice the plan-frame norm. In them, a comparison road tracking
`t A + k B` sits at `(clock, k)`, and a wall tracking `j A' + (js + φ/m + t) B` sits at
`(j, φ/m + clock)`, both within `1/2000`. Consecutive clocks then differ by at most `1/40`. So the
vertex at the floor (ceiling) of a cut parameter is within `1/40` below (above) the cut level.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- Source-frame coordinates of the scaled position of a lattice point; its cell is their
floor. -/
def cellCoord (I : Run P p S) (o : Fin 2) (v : ℤ × ℤ) : Fin 2 → ℝ :=
  sourceFrame I o ((1 / (I.n : ℝ)) • toPlane v)

theorem sourceFrame_eq_oriented (I : Run P p S) (o : Fin 2) (x : Plane) :
    sourceFrame I o x = orientedFrame I.plan.g o x := by
  fin_cases o <;> funext i <;> fin_cases i <;> rfl

theorem abs_sourceFrame_le (I : Run P p S) (o : Fin 2) (y : Plane) (k : Fin 2) :
    |sourceFrame I o y k| ≤ 2 * ‖(Recipes.Primary.geometry I o).frame y‖ := by
  rw [sourceFrame_eq_oriented, Recipes.Primary.norm_geometry_frame]
  have hk : |orientedFrame I.plan.g o y k| ≤ ‖abFrame I.plan.g y‖ := by
    rcases fin_two_cases k with rfl | rfl
    · rw [orientedFrame_zero, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (abFrame I.plan.g y) o
    · rw [orientedFrame_one, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (abFrame I.plan.g y) _
  exact hk.trans (norm_abFrame_le_two I.plan.g y)

theorem sourceFrame_directionA (I : Run P p S) (o : Fin 2) :
    sourceFrame I o (Roads.directionA (Recipes.Primary.geometry I o)) 0 = 1 ∧
      sourceFrame I o (Roads.directionA (Recipes.Primary.geometry I o)) 1 = 0 := by
  rw [sourceFrame_eq_oriented, orientedFrame_zero, orientedFrame_one]
  exact ⟨abFrame_directionA_geometry_self I o, abFrame_directionA_geometry_transverse I o⟩

theorem sourceFrame_directionB (I : Run P p S) (o : Fin 2) :
    sourceFrame I o (Roads.directionB (Recipes.Primary.geometry I o)) 0 = 0 ∧
      sourceFrame I o (Roads.directionB (Recipes.Primary.geometry I o)) 1 = 1 := by
  rw [sourceFrame_eq_oriented, orientedFrame_zero, orientedFrame_one]
  exact ⟨PilotPrimary.abFrame_directionB_geometry_self I o,
    abFrame_directionB_geometry_transverse I o⟩

/-- The cell coordinates move by at most `1/50` along a grid edge. -/
theorem abs_cellCoord_sub_adj_le (I : Run P p S) (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    {u v : ℤ × ℤ} (h : grid.Adj u v) (k : Fin 2) :
    |cellCoord I o v k - cellCoord I o u k| ≤ 1 / 50 := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hsub : cellCoord I o v k - cellCoord I o u k =
      sourceFrame I o ((1 / (I.n : ℝ)) • (toPlane v - toPlane u)) k := by
    unfold cellCoord
    rw [smul_sub, map_sub, Pi.sub_apply]
  rw [hsub]
  refine (abs_sourceFrame_le I o _ k).trans ?_
  rw [Recipes.Primary.norm_geometry_frame, map_smul, norm_smul]
  have hop := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (toPlane v - toPlane u)
  rw [Roads.norm_toPlane_sub_of_adj h, mul_one] at hop
  have hop' : ‖I.plan.g.frame (toPlane v - toPlane u)‖ ≤
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := hop
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (I.n : ℝ))]
  have hF : 0 ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := norm_nonneg _
  rw [div_mul_eq_mul_div, one_mul, ← mul_div_assoc, div_le_div_iff₀ hn (by norm_num)]
  nlinarith

/-- **A tracked comparison road sits at `(clock, k)`** in cell coordinates. -/
theorem comparison_position (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk) (k : ℝ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
        (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          k • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (q : ℤ) :
    |cellCoord I o (R.1.1 q) 0 - R.1.2 q| ≤ 1 / 2000 ∧
      |cellCoord I o (R.1.1 q) 1 - k| ≤ 1 / 2000 := by
  have hs := Recipes.Primary.slope_lt_quarter I
  have hs0 := Recipes.Primary.slope_nonneg I
  have hd := hR q
  rw [P1.walkPoint_int] at hd
  set d := (1 / (I.n : ℝ)) • toPlane (R.1.1 q) -
    (R.1.2 q • Roads.directionA (Recipes.Primary.geometry I o) +
      k • Roads.directionB (Recipes.Primary.geometry I o)) with hd_def
  have hsplit : cellCoord I o (R.1.1 q) = sourceFrame I o d +
      (R.1.2 q • sourceFrame I o (Roads.directionA (Recipes.Primary.geometry I o)) +
        k • sourceFrame I o (Roads.directionB (Recipes.Primary.geometry I o))) := by
    have hv : (1 / (I.n : ℝ)) • toPlane (R.1.1 q) = d +
        (R.1.2 q • Roads.directionA (Recipes.Primary.geometry I o) +
          k • Roads.directionB (Recipes.Primary.geometry I o)) := by
      rw [hd_def]
      abel
    unfold cellCoord
    rw [hv, map_add, map_add, map_smul, map_smul]
  obtain ⟨a0, a1⟩ := sourceFrame_directionA I o
  obtain ⟨b0, b1⟩ := sourceFrame_directionB I o
  have e0 := congrFun hsplit 0
  have e1 := congrFun hsplit 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a0, a1, b0, b1] at e0 e1
  have h0 := abs_sourceFrame_le I o d 0
  have h1 := abs_sourceFrame_le I o d 1
  have hb : 2 * ‖(Recipes.Primary.geometry I o).frame d‖ ≤ 1 / 2000 := by linarith
  constructor
  · rw [e0]
    have : sourceFrame I o d 0 + (R.1.2 q * 1 + k * 0) - R.1.2 q = sourceFrame I o d 0 := by ring
    rw [this]
    exact h0.trans hb
  · rw [e1]
    have : sourceFrame I o d 1 + (R.1.2 q * 0 + k * 1) - k = sourceFrame I o d 1 := by ring
    rw [this]
    exact h1.trans hb

/-- **A tracked wall sits at `(j, φ/m + clock)`** in cell coordinates. -/
theorem wall_position (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk) (j : ℤ) (wf : ℝ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
        ((j : ℝ) • (Deterministic.Slots.slopedFrame (Recipes.Primary.geometry I o)).symm
            (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I + wf) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          R.1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (q : ℤ) :
    |cellCoord I o (R.1.1 q) 0 - j| ≤ 1 / 2000 ∧
      |cellCoord I o (R.1.1 q) 1 - (wf + R.1.2 q)| ≤ 1 / 2000 := by
  have hs := Recipes.Primary.slope_lt_quarter I
  have hs0 := Recipes.Primary.slope_nonneg I
  have hd := hR q
  rw [P1.walkPoint_int] at hd
  have hA'' : (Deterministic.Slots.slopedFrame (Recipes.Primary.geometry I o)).symm
      (Pi.single 0 1) = Roads.directionA (Recipes.Primary.geometry I o) -
        Recipes.Primary.slope I • Roads.directionB (Recipes.Primary.geometry I o) := by
    have h1 := Deterministic.Slots.slopedFrame_symm_baseline (Recipes.Primary.geometry I o)
    rw [Deterministic.Slots.slopedFrame_symm_vertical, Recipes.Primary.geometry_s_real] at h1
    rw [← h1]
    abel
  rw [hA''] at hd
  set d := (1 / (I.n : ℝ)) • toPlane (R.1.1 q) -
    ((j : ℝ) • (Roads.directionA (Recipes.Primary.geometry I o) -
        Recipes.Primary.slope I • Roads.directionB (Recipes.Primary.geometry I o)) +
      ((j : ℝ) * Recipes.Primary.slope I + wf) • Roads.directionB (Recipes.Primary.geometry I o) +
      R.1.2 q • Roads.directionB (Recipes.Primary.geometry I o)) with hd_def
  have hsplit : cellCoord I o (R.1.1 q) = sourceFrame I o d +
      ((j : ℝ) • sourceFrame I o (Roads.directionA (Recipes.Primary.geometry I o)) +
        (wf + R.1.2 q) • sourceFrame I o (Roads.directionB (Recipes.Primary.geometry I o))) := by
    have hv : (1 / (I.n : ℝ)) • toPlane (R.1.1 q) = d +
        ((j : ℝ) • Roads.directionA (Recipes.Primary.geometry I o) +
          (wf + R.1.2 q) • Roads.directionB (Recipes.Primary.geometry I o)) := by
      rw [hd_def]
      module
    unfold cellCoord
    rw [hv, map_add, map_add, map_smul, map_smul]
  obtain ⟨a0, a1⟩ := sourceFrame_directionA I o
  obtain ⟨b0, b1⟩ := sourceFrame_directionB I o
  have e0 := congrFun hsplit 0
  have e1 := congrFun hsplit 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a0, a1, b0, b1] at e0 e1
  have h0 := abs_sourceFrame_le I o d 0
  have h1 := abs_sourceFrame_le I o d 1
  have hb : 2 * ‖(Recipes.Primary.geometry I o).frame d‖ ≤ 1 / 2000 := by linarith
  constructor
  · rw [e0]
    have : sourceFrame I o d 0 + ((j : ℝ) * 1 + (wf + R.1.2 q) * 0) - j = sourceFrame I o d 0 := by
      ring
    rw [this]
    exact h0.trans hb
  · rw [e1]
    have : sourceFrame I o d 1 + ((j : ℝ) * 0 + (wf + R.1.2 q) * 1) - (wf + R.1.2 q) =
        sourceFrame I o d 1 := by ring
    rw [this]
    exact h1.trans hb

/-- Along a road tracked in coordinate `a` with offset `off`, consecutive clocks differ by at
most `1/40`. -/
theorem clock_step_le (I : Run P p S) (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (a : Fin 2) (off : ℝ)
    (hR : ∀ q : ℤ, |cellCoord I o (R.1.1 q) a - (off + R.1.2 q)| ≤ 1 / 2000) (q : ℤ) :
    R.1.2 ((q + 1 : ℤ) : ℝ) - R.1.2 (q : ℝ) ≤ 1 / 40 := by
  have hadj := R.2.1 q
  have h1 := abs_cellCoord_sub_adj_le I o hfine hadj a
  have h2 := hR q
  have h3 := hR (q + 1)
  rw [abs_le] at h1 h2 h3
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The vertex at the floor of a cut** is within `1/40` below the cut level, in the tracked
coordinate. -/
theorem floor_cut_position (I : Run P p S) (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (a : Fin 2) (off : ℝ)
    (hR : ∀ q : ℤ, |cellCoord I o (R.1.1 q) a - (off + R.1.2 q)| ≤ 1 / 2000) (t : ℝ) :
    off + t - 1 / 30 ≤ cellCoord I o (R.1.1 ⌊cutParameter R t⌋) a ∧
      cellCoord I o (R.1.1 ⌊cutParameter R t⌋) a ≤ off + t + 1 / 2000 := by
  set q := ⌊cutParameter R t⌋
  have hle := clock_floor_cutParameter_le R t
  have hge : t ≤ R.1.2 ((q + 1 : ℤ) : ℝ) := by
    rw [← P1.clock_cutParameter R t]
    apply P1.clock_monotone R
    push_cast
    exact (Int.lt_floor_add_one _).le
  have hstep := clock_step_le I o hfine R a off hR q
  have hq := hR q
  rw [abs_le] at hq
  constructor <;> linarith [hq.1, hq.2]

/-- **The vertex at the ceiling of a cut** is within `1/40` above the cut level, in the tracked
coordinate. -/
theorem ceil_cut_position (I : Run P p S) (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (a : Fin 2) (off : ℝ)
    (hR : ∀ q : ℤ, |cellCoord I o (R.1.1 q) a - (off + R.1.2 q)| ≤ 1 / 2000) (t : ℝ) :
    off + t - 1 / 2000 ≤ cellCoord I o (R.1.1 ⌈cutParameter R t⌉) a ∧
      cellCoord I o (R.1.1 ⌈cutParameter R t⌉) a ≤ off + t + 1 / 30 := by
  set q := ⌈cutParameter R t⌉
  have hge := le_clock_ceil_cutParameter R t
  have hle : R.1.2 ((q - 1 + 1 - 1 : ℤ) : ℝ) ≤ t := by
    rw [← P1.clock_cutParameter R t]
    apply P1.clock_monotone R
    have := Int.ceil_lt_add_one (cutParameter R t)
    push_cast
    linarith
  have hstep := clock_step_le I o hfine R a off hR (q - 1)
  have hq := hR q
  rw [abs_le] at hq
  have e1 : ((q - 1 + 1 : ℤ) : ℝ) = (q : ℝ) := by push_cast; ring
  have e2 : ((q - 1 + 1 - 1 : ℤ) : ℝ) = ((q - 1 : ℤ) : ℝ) := by push_cast; ring
  rw [e1] at hstep
  rw [e2] at hle
  constructor <;> linarith [hq.1, hq.2]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
