/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.PocketSidesDrift
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.ShiftMeasurable
public import AhlbergHoffman.A2.PartE.Route.DriftBox

/-!
# Integrability of the drift

Domination bounds the drift by twice the weight of
the radius-two box. The crossing marginal bound and the second moment give
integrability, which passes to the conditional measure.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem measurable_cocycle_eval (B : Config → Vertex → Vertex → ℝ) (hB : Measurable B)
    {x y : State → Vertex} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ξ : State => B ξ.ω (x ξ) (y ξ)) := by
  have hm : Measurable (fun p : Config × (Vertex × Vertex) => B p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_left fun p =>
      (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hB)
  exact hm.comp (State.coord_measurable.fst.prodMk (hx.prodMk hy))

theorem aemeasurable_drift {P : Measure Config} {C : Canon} (hC : IsCanon P C)
    {r₁ r₂ a : Slope} (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P)
    (ha : a ∈ slopeSet P) :
    AEMeasurable (drift C r₁ r₂ a) (crossMeasure (level C r₁ r₂) P) := by
  have hm (r : Slope) (hr : r ∈ slopeSet P) : AEMeasurable (C.B r) P := by
    apply aemeasurable_pi_iff.mpr
    intro x
    exact aemeasurable_pi_iff.mpr fun y =>
      OneCornerCrossingAux.aemeasurable_canon_coordinate hC hr x y
  obtain ⟨B₁, hB₁, he₁⟩ := hm r₁ hr₁
  obtain ⟨B₂, hB₂, he₂⟩ := hm r₂ hr₂
  obtain ⟨Bₐ, hBₐ, heₐ⟩ := hm a ha
  let A : Config → Vertex → ℝ := fun ω x => B₂ ω 0 x - B₁ ω 0 x
  have hA (x : Vertex) : Measurable (fun ω => A ω x) :=
    (((measurable_pi_apply x).comp ((measurable_pi_apply 0).comp hB₂))).sub
      ((measurable_pi_apply x).comp ((measurable_pi_apply 0).comp hB₁))
  have hx : Measurable (fun ξ : State => xMinus A ξ 0) :=
    (measurable_of_countable (fun p : Vertex × Fin 4 => corner p.1 p.2)).comp
      (State.coord_measurable.snd.snd.fst.prodMk State.coord_measurable.snd.snd.snd)
  have hp : Measurable (fun ξ : State => xMinus A ξ (-1)) := by
    have hd := (OneCornerCrossingAux.measurable_crossing_data hA).1.comp
      ((State.coord_measurable.fst.prodMk State.coord_measurable.snd.fst).prodMk
        (State.coord_measurable.snd.snd.fst.prodMk State.coord_measurable.snd.snd.snd))
    exact (measurable_of_countable (fun p : Vertex × Fin 4 => corner p.1 p.2)).comp hd
  have hf := (measurable_cocycle_eval B₂ hB₂ hx hp).sub
    (measurable_cocycle_eval Bₐ hBₐ hx hp)
  apply hf.aemeasurable.congr
  filter_upwards [OneCornerCrossingAux.ae_crossMeasure_environment he₁,
    OneCornerCrossingAux.ae_crossMeasure_environment he₂,
    OneCornerCrossingAux.ae_crossMeasure_environment heₐ] with ξ h₁ h₂ hₐ
  have he : A ξ.ω = level C r₁ r₂ ξ.ω := by
    funext x
    simp only [A, level, ← h₁, ← h₂]
  simp only [Pi.sub_apply, drift, xMinus, crossAt_neg_one, crossPrev, crossAt_zero, he, ← h₂, ← hₐ]

theorem xMinus_zero_neg_one_box {A : Config → Vertex → ℝ} {ξ : State} (hq : ξ.q = 0) :
    max |(xMinus A ξ 0).1| |(xMinus A ξ 0).2| ≤ (2 : ℤ) ∧
    max |(xMinus A ξ (-1)).1| |(xMinus A ξ (-1)).2| ≤ (2 : ℤ) := by
  have hzero (i : Fin 4) : max |(corner 0 i).1| |(corner 0 i).2| ≤ (2 : ℤ) := by
    fin_cases i <;> norm_num [corner]
  have hprev (i j : Fin 4) : max |(corner (step i) j).1| |(corner (step i) j).2| ≤ (2 : ℤ) := by
    fin_cases i <;> fin_cases j <;> norm_num [corner, step]
  constructor
  · simpa only [xMinus_zero, hq] using hzero ξ.i
  · simpa only [xMinus, crossAt_neg_one, crossPrev, succData, succEdge, hq, zero_add] using
      hprev ξ.i (partner (bits (A ξ.ω) ξ.s (step ξ.i)) (ξ.i + 2))

end OneCornerPocketAux

theorem Route.F116 (hF101 : Stmt.F101) (hF105 : Stmt.F105) : Stmt.F116 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha _ hr₁ hr₂ _
  have haD := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hu.1.1 ha
  have hb : ∀ᵐ ξ ∂crossMeasure (level C r₁ r₂) P,
      |drift C r₁ r₂ a ξ| ≤ 2 * PartE.boxWeight ξ.ω 2 := by
    filter_upwards [OneCornerCrossingAux.ae_crossMeasure_environment (hF101 P hP hC hr₂.1),
      OneCornerCrossingAux.ae_crossMeasure_environment (hF101 P hP hC haD),
      OneCornerCrossingAux.ae_mem_crossSet
        (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1)] with ξ h₂ hₐ hc
    have hx := OneCornerPocketAux.xMinus_zero_neg_one_box (A := level C r₁ r₂) hc.1
    have hT := PartE.passageTime_le_edgeBoxWeight (ω := ξ.ω) hx.1 hx.2
    rw [← PartE.driftBox_boxWeight_eq_edgeBoxWeight] at hT
    exact (abs_sub _ _).trans ((add_le_add (h₂.2.1 _ _) (hₐ.2.1 _ _)).trans (by linarith))
  refine ⟨?_, hb⟩
  have hW₁ := (PartE.memLp_two_boxWeight_route P hP 1).const_mul 4
  have hW₂ := PartE.memLp_two_boxWeight_route P hP 2
  have hW₀ : (0 : Config → ℝ) ≤ fun ω => 4 * PartE.boxWeight ω 1 :=
    fun ω => mul_nonneg (by norm_num) (by unfold PartE.boxWeight; positivity)
  have hle := (hF105 P hP hC hr₁.1 hr₂.1).2
  have hint : Integrable (fun ξ : State => PartE.boxWeight ξ.ω 2)
      (crossMeasure (level C r₁ r₂) P) :=
    PartE.integrable_comp_of_fibre_bound (π := fun ξ : State => ξ.ω) State.coord_measurable.fst ENNReal.one_ne_top hW₁ hW₂ hW₀
      (by simpa only [one_smul] using hle)
  have hmeas := OneCornerPocketAux.aemeasurable_drift hC hr₁.1 hr₂.1 haD
  have hi := (hint.const_mul 2).mono' hmeas.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)
  unfold plusMeasure ProbabilityTheory.cond
  by_cases h0 : crossMeasure (level C r₁ r₂) P (plusSet (level C r₁ r₂) u) = 0
  · rw [Measure.restrict_eq_zero.mpr h0, smul_zero]
    exact integrable_zero_measure
  · exact (hi.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.mpr h0)

end AhlbergHoffman.A2.PartF
