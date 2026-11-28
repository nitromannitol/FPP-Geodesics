/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic

/-!
# Helpers for the moment bounds

* every edge weight is in `L^{2+ε}`, hence integrable (A2 (ii));
* `T(u, u + e_i) ≤ ω({u, u + e_i})` (one-edge walk);
* integrability of `T(x, y)` propagates along the triangle inequality, so every passage time is
  integrable (induction along a coordinate path);
* `f_0 = vertexWeight · 0 ∈ L^{2+ε}`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

variable {P : Measure Config}

/-- Under A2 (ii), every edge weight is in `L^{2+ε}`. -/
theorem memLp_weight {ε : ℝ} (hε : 0 < ε) (hm : ∀ e : Edge, ∫⁻ ω, (ω e : ℝ≥0∞) ^ (2 + ε) ∂P < ∞)
    (e : Edge) : MemLp (fun ω : Config => (ω e : ℝ)) (ENNReal.ofReal (2 + ε)) P := by
  have hq : (0 : ℝ) < 2 + ε := by linarith
  have hm' : AEStronglyMeasurable (fun ω : Config => (ω e : ℝ)) P :=
    (measurable_pi_apply e).coe_nnreal_real.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top hm').2 ?_
  rw [ENNReal.toReal_ofReal hq.le]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (hm e)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- Under A2 (ii), every edge weight is integrable. -/
theorem integrable_weight [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) (e : Edge) :
    Integrable (fun ω : Config => (ω e : ℝ)) P := by
  obtain ⟨ε, hε, hm⟩ := hm
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (memLp_weight hε hm e).integrable h1

theorem adj_add_right (u : ℤ × ℤ) : grid.Adj u (u + (1, 0)) := by
  simp [grid]

theorem adj_add_up (u : ℤ × ℤ) : grid.Adj u (u + (0, 1)) := by
  simp [grid]

theorem passageTime_le_hEdge (ω : Config) (u : ℤ × ℤ) :
    passageTime ω u (u + (1, 0)) ≤ ω (hEdge u) :=
  (Shape.passageTime_le_walkCost ω (adj_add_right u).toWalk).trans_eq (by
    rw [SimpleGraph.Adj.toWalk, Shape.walkCost_cons, Shape.walkCost_nil, add_zero]
    rfl)

theorem passageTime_le_vEdge (ω : Config) (u : ℤ × ℤ) :
    passageTime ω u (u + (0, 1)) ≤ ω (vEdge u) :=
  (Shape.passageTime_le_walkCost ω (adj_add_up u).toWalk).trans_eq (by
    rw [SimpleGraph.Adj.toWalk, Shape.walkCost_cons, Shape.walkCost_nil, add_zero]
    rfl)

/-- Integrability of the passage time between `x` and `y`. -/
def IntegrablePT (P : Measure Config) (x y : ℤ × ℤ) : Prop :=
  Integrable (fun ω => (passageTime ω x y : ℝ)) P

theorem IntegrablePT.symm {x y : ℤ × ℤ} (h : IntegrablePT P x y) : IntegrablePT P y x := by
  unfold IntegrablePT at *
  simpa only [Shape.passageTime_symm _ y x] using h

theorem IntegrablePT.trans {x y z : ℤ × ℤ} (h₁ : IntegrablePT P x y) (h₂ : IntegrablePT P y z) :
    IntegrablePT P x z := by
  refine (h₁.add h₂).mono' (Shape.measurable_passageTime_real x z).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast Shape.passageTime_triangle ω x y z

theorem integrablePT_hstep [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) (u : ℤ × ℤ) :
    IntegrablePT P u (u + (1, 0)) :=
  (integrable_weight hm (hEdge u)).mono' (Shape.measurable_passageTime_real _ _).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast passageTime_le_hEdge ω u)

theorem integrablePT_vstep [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) (u : ℤ × ℤ) :
    IntegrablePT P u (u + (0, 1)) :=
  (integrable_weight hm (vEdge u)).mono' (Shape.measurable_passageTime_real _ _).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast passageTime_le_vEdge ω u)

theorem integrablePT_self (x : ℤ × ℤ) : IntegrablePT P x x := by
  unfold IntegrablePT
  simp only [Shape.passageTime_self, NNReal.coe_zero]
  exact integrable_zero _ _ _

theorem integrablePT_hline [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) (x : ℤ × ℤ)
    (a : ℤ) : IntegrablePT P x (x + (a, 0)) := by
  have hnat : ∀ (y : ℤ × ℤ) (n : ℕ), IntegrablePT P y (y + ((n : ℤ), 0)) := by
    intro y n
    induction n with
    | zero =>
      convert integrablePT_self (P := P) y using 2
      ext <;> simp
    | succ n ih =>
      refine ih.trans ?_
      have h := integrablePT_hstep hm (y + ((n : ℤ), 0))
      have e : y + ((n : ℤ), 0) + (1, 0) = y + (((n + 1 : ℕ) : ℤ), 0) := by
        ext <;> simp [add_assoc]
      rwa [e] at h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact hnat x n
  · have h := (hnat (x + (-(n : ℤ), 0)) n).symm
    have e : x + (-(n : ℤ), 0) + ((n : ℤ), 0) = x := by ext <;> simp
    rwa [e] at h

theorem integrablePT_vline [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) (x : ℤ × ℤ)
    (b : ℤ) : IntegrablePT P x (x + (0, b)) := by
  have hnat : ∀ (y : ℤ × ℤ) (n : ℕ), IntegrablePT P y (y + (0, (n : ℤ))) := by
    intro y n
    induction n with
    | zero =>
      convert integrablePT_self (P := P) y using 2
      ext <;> simp
    | succ n ih =>
      refine ih.trans ?_
      have h := integrablePT_vstep hm (y + (0, (n : ℤ)))
      have e : y + (0, (n : ℤ)) + (0, 1) = y + (0, ((n + 1 : ℕ) : ℤ)) := by
        ext <;> simp [add_assoc]
      rwa [e] at h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · exact hnat x n
  · have h := (hnat (x + (0, -(n : ℤ))) n).symm
    have e : x + (0, -(n : ℤ)) + (0, (n : ℤ)) = x := by ext <;> simp
    rwa [e] at h

/-- **Integrable passage times (helper).** Every passage time is integrable under A2 (ii). -/
theorem integrable_passageTime_of_moment' [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P)
    (x y : ℤ × ℤ) : Integrable (fun ω => (passageTime ω x y : ℝ)) P := by
  have h1 := integrablePT_hline hm x (y.1 - x.1)
  have h2 := integrablePT_vline hm (x + (y.1 - x.1, 0)) (y.2 - x.2)
  have e : x + (y.1 - x.1, 0) + (0, y.2 - x.2) = y := by ext <;> simp
  rw [e] at h2
  exact h1.trans h2

/-- **The vertex weight has a moment (helper).** The vertex weight at the origin is in `L^{2+ε}`. -/
theorem exists_memLp_vertexWeight' [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) :
    ∃ q : ℝ, 2 < q ∧ MemLp (fun ω => vertexWeight ω 0) (ENNReal.ofReal q) P := by
  obtain ⟨ε, hε, hm⟩ := hm
  refine ⟨2 + ε, by linarith, ?_⟩
  have h := ((((memLp_weight hε hm (hEdge 0)).add (memLp_weight hε hm (vEdge 0))).add
    (memLp_weight hε hm (hEdge (0 - (1, 0))))).add (memLp_weight hε hm (vEdge (0 - (0, 1)))))
  exact h

end AhlbergHoffman.A2
