/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.FixedPeriods
import AhlbergHoffman.Strict.R415.Recipes.Extraction.CutSkeleton

/-! # A translated MI box for any bounded road window

The deterministic box center is the phase
origin plus the window's initial marked period. Its position can be
arbitrary; translation invariance keeps the deficit mean uniform.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def planRadius {f : FlatFace μ} (b : Plan f) (M : ℕ) : ℝ :=
  ‖b.g.frame.symm.toContinuousLinearMap‖*((b.g.s : ℝ)/1000) +
    ((M : ℝ)+1)*(‖directionA b.g‖+‖directionB b.g‖)+1

def roadRadius (I : Run P p S) (M : ℕ) : ℝ := planRadius I.plan M

theorem roadRadius_pos (I : Run P p S) (M : ℕ) : 0 < roadRadius I M := by
  have hs : 0 ≤ (I.plan.g.s : ℝ)/1000 := by have := I.plan.g.s_pos; positivity
  dsimp only [roadRadius,planRadius]
  positivity

theorem direction_norm_le (I : Run P p S) (o : Fin 2) :
    ‖LocalComparison.direction I o‖ ≤ ‖directionA I.plan.g‖+‖directionB I.plan.g‖ := by
  fin_cases o
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Tracking bounds the entire marked block after translating its initial
nominal point to zero. This is deterministic, before any MI estimate. -/
theorem translated_road_in_box (I : Run P p S) (M : ℕ) (o : Fin 2)
    (R : ParametrizedWalk) (z : ℤ × ℤ) (A : ℤ)
    (hR : ∀ u, ‖I.plan.g.frame ((1/(I.n : ℝ)) • (walkPoint R u-toPlane z) -
      R.1.2 u • LocalComparison.direction I o)‖ ≤ (I.plan.g.s : ℝ)/1000)
    (hn : roadRadius I M ≤ (I.n : ℝ)) :
    let Z := z+A • I.periods o
    let R' := P1.translateRoad R (-Z)
    Access.InRoadBox R' (cutParameter R A) (cutParameter R (A+M+1 : ℤ))
      (I.n : ℕ) 2 (4*roadRadius I M+1) := by
  intro Z R'
  have hnpos : (0 : ℝ) < I.n := by exact_mod_cast I.n.pos
  let B := roadRadius I M
  have hB : 0 < B := roadRadius_pos I M
  have hZ : (1/(I.n : ℝ)) • toPlane Z =
      (1/(I.n : ℝ)) • toPlane z + (A : ℝ) • LocalComparison.direction I o := by
    rw [R418.toPlane_add,R418.toPlane_zsmul,LocalComparison.toPlane_periods,smul_add,smul_smul,smul_smul]
    congr 1
    rw [show 1/(I.n : ℝ)*(A : ℝ)*(I.n : ℝ) = (A : ℝ) by field_simp]
  have hp (u : ℝ) (hu : u ∈ Icc (cutParameter R A) (cutParameter R (A+M+1 : ℤ))) :
      ‖walkPoint R' u‖ ≤ (I.n : ℝ)*B := by
    have ht : R.1.2 u ∈ Icc (A : ℝ) (((A+M+1 : ℤ) : ℝ)) :=
      ⟨by simpa only [P1.clock_cutParameter] using P1.clock_monotone R hu.1,
        by simpa only [P1.clock_cutParameter] using P1.clock_monotone R hu.2⟩
    have hlevel : |R.1.2 u-A| ≤ (M : ℝ)+1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      push_cast at ht
      linarith only [ht.2]
    let e := (1/(I.n : ℝ)) • (walkPoint R u-toPlane z) - R.1.2 u • LocalComparison.direction I o
    have he : ‖e‖ ≤ ‖I.plan.g.frame.symm.toContinuousLinearMap‖*((I.plan.g.s : ℝ)/1000) := by
      have hop := I.plan.g.frame.symm.toContinuousLinearMap.le_opNorm (I.plan.g.frame e)
      change ‖I.plan.g.frame.symm (I.plan.g.frame e)‖ ≤ _ at hop
      rw [ContinuousLinearEquiv.symm_apply_apply] at hop
      exact hop.trans (mul_le_mul_of_nonneg_left (hR u) (norm_nonneg _))
    have heq : (1/(I.n : ℝ)) • walkPoint R' u =
        e+(R.1.2 u-A) • LocalComparison.direction I o := by
      change (1/(I.n : ℝ)) • walkPoint (P1.translateRoad R (-Z)) u = _
      rw [P1.walkPoint_translate,R418.toPlane_neg,← sub_eq_add_neg,smul_sub,hZ]
      dsimp only [e]
      module
    have hscaled : ‖(1/(I.n : ℝ)) • walkPoint R' u‖ ≤ B := by
      rw [heq]
      have hv := norm_nonneg (LocalComparison.direction I o)
      calc _ ≤ ‖e‖+‖(R.1.2 u-A) • LocalComparison.direction I o‖ := norm_add_le _ _
        _ = ‖e‖+|R.1.2 u-A| *‖LocalComparison.direction I o‖ := by rw [norm_smul,Real.norm_eq_abs]
        _ ≤ ‖I.plan.g.frame.symm.toContinuousLinearMap‖*((I.plan.g.s : ℝ)/1000) +
            ((M : ℝ)+1)*(‖directionA I.plan.g‖+‖directionB I.plan.g‖) :=
          add_le_add he (mul_le_mul hlevel (direction_norm_le I o) hv (by positivity))
        _ ≤ B := by dsimp only [B,roadRadius,planRadius]; linarith
    have hpoint : walkPoint R' u = (I.n : ℝ) • ((1/(I.n : ℝ)) • walkPoint R' u) := by
      rw [smul_smul,mul_one_div_cancel hnpos.ne',one_smul]
    calc ‖walkPoint R' u‖ = ‖(I.n : ℝ) • ((1/(I.n : ℝ)) • walkPoint R' u)‖ := congrArg norm hpoint
      _ = (I.n : ℝ)*‖(1/(I.n : ℝ)) • walkPoint R' u‖ := by rw [norm_smul,Real.norm_of_nonneg hnpos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hscaled hnpos.le
  constructor
  · intro u hu i
    have hi := PiLp.norm_apply_le (walkPoint R' u) i
    rw [Real.norm_eq_abs] at hi
    have hm := hp u hu
    change |walkPoint R' u i| ≤ ((I.n : ℕ) : ℝ)^(2 : ℝ)
    rw [Real.rpow_two]
    change |walkPoint R' u i| ≤ (I.n : ℝ)^2
    exact hi.trans (hm.trans (by nlinarith only [hn,hnpos]))
  · intro u hu v hv
    have hpair := (Recipes.Extraction.planeL1_le_two_norm (walkPoint R' v-walkPoint R' u)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 2))
    have hu' := hp u hu
    have hv' := hp v hv
    change planeL1 (walkPoint R' v-walkPoint R' u) ≤ (4*B+1)*(I.n : ℝ)
    linarith only [hpair,hu',hv',hnpos]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
