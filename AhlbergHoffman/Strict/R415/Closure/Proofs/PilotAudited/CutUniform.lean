/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Replacement
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Recipe
import Mathlib.Tactic

/-! # The common cut event, uniformly in the threshold

* **The source design meets the hypotheses of the cut-event bound.** Its separation is
  four times the envelope plus support radius, so it dominates twice their sum when the exterior
  geometry factor is `1`, as at the source frame (`sourceDesign_sep`). Points spaced by the separation plus one along the first axis fit in the
  mark box (`sourceDesign_tuples`). The gauge exponent is the midpoint between
  `max (initializationExponent p) (chi p)` and `1` (`max_lt_gaugeExponent`), and the weak-law
  balance is the numeric clause for the candidate count (`sourceDesign_balance`).
* **The bound.** The complement of the cut event is covered by the complement of the regular event
  (null), the two cut-event complements (`1/32` each) and the preimages of the
  metric-event complements under the template environments, which have law `P`
  (`1/(16 links)` each). In total `0 + 1/16 + 1/16 = 1/8` (`cut_compl_le`).
* **The threshold** combines the ordered schedule's own threshold (giving `Side` and the fineness
  bound), the threshold of the metric events and the cut-event thresholds of both orientations
  (`cut_uniform_of`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Recipes.Extraction

variable {μ : PlaneNorm} {p : ℝ}

/-! ### The source design and the hypotheses of the cut-event bound -/

theorem sourceDesign_sep {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (H m : ℕ)
    (hG : exteriorGeometryFactor g o = 1) :
    2 * (RealizedAccess.envelopeRadius (sourceDesign p g o H m) H +
      (sourceDesign p g o H m).supportRadius + 2) ≤ (sourceDesign p g o H m).separation := by
  simp only [sourceDesign, RealizedAccess.envelopeRadius, hG, mul_one]
  omega

theorem sourceDesign_tuples {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (H m : ℕ)
    (hm : 4 ≤ m) : (separatedTuples (sourceDesign p g o H m)).Nonempty := by
  set D := sourceDesign p g o H m with hD
  set K : ℕ := 8 * H + 20 + 4 + cutWindow H + 1 with hK
  have hcand : (D.candidates : ℕ) = m := by
    show max 4 m = m
    omega
  have hsep : D.separation = 800 * K + 4 := by
    simp only [hD, sourceDesign, RealizedAccess.envelopeRadius, hK]
    omega
  have hR : D.markRadius = 100 * m * (100 * K + 1) := by
    simp only [hD, sourceDesign, candidateRadius, RealizedAccess.envelopeRadius, hK]
  let v : Fin (D.candidates : ℕ) → ℤ × ℤ := fun i => (((i : ℕ) * (D.separation + 1) : ℕ), 0)
  have hv : ∀ i, v i ∈ markOffsets D.markRadius := by
    intro i
    have hi : (i : ℕ) < m := hcand ▸ i.isLt
    have hle : (i : ℕ) * (D.separation + 1) ≤ D.markRadius := by
      rw [hsep, hR]
      calc (i : ℕ) * (800 * K + 4 + 1) ≤ m * (800 * K + 4 + 1) :=
            Nat.mul_le_mul_right _ hi.le
        _ ≤ m * (100 * (100 * K + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 100 * m * (100 * K + 1) := by ring
    have hle' : (((i : ℕ) * (D.separation + 1) : ℕ) : ℤ) ≤ (D.markRadius : ℤ) := by
      exact_mod_cast hle
    have h0 : (0 : ℤ) ≤ (((i : ℕ) * (D.separation + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    have hR0 : (0 : ℤ) ≤ (D.markRadius : ℤ) := Nat.cast_nonneg _
    show ((((i : ℕ) * (D.separation + 1) : ℕ) : ℤ), (0 : ℤ)) ∈ markOffsets D.markRadius
    simp only [markOffsets, cellBox, Finset.mem_product, Finset.mem_Icc]
    generalize (((i : ℕ) * (D.separation + 1) : ℕ) : ℤ) = x at hle' h0 ⊢
    generalize (D.markRadius : ℤ) = R at hle' hR0 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  let tup : Fin (D.candidates : ℕ) → Fin (markOffsets D.markRadius).card :=
    fun i => (markOffsets D.markRadius).equivFin ⟨v i, hv i⟩
  have hoff : ∀ i, markOffset D.markRadius (tup i) = v i := by
    intro i
    simp only [markOffset, tup, Equiv.symm_apply_apply]
  refine ⟨tup, ?_⟩
  simp only [separatedTuples, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i j hij
  rw [hoff i, hoff j]
  refine lt_max_of_lt_left ?_
  have hij' : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := fun h => hij (Fin.ext (by exact_mod_cast h))
  have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hij')
  show (D.separation : ℤ) < |(((i : ℕ) * (D.separation + 1) : ℕ) : ℤ) -
    (((j : ℕ) * (D.separation + 1) : ℕ) : ℤ)|
  generalize D.separation = s
  have heq : (((i : ℕ) * (s + 1) : ℕ) : ℤ) - (((j : ℕ) * (s + 1) : ℕ) : ℤ) =
      (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * ((s : ℤ) + 1) := by
    push_cast
    ring
  have hs : (0 : ℤ) < (s : ℤ) + 1 := by positivity
  rw [heq, abs_mul, abs_of_pos hs]
  nlinarith

theorem max_lt_gaugeExponent (hp : 1 < p) :
    max (P10.initializationExponent p) (chi p) < gaugeExponent p := by
  have hchi : chi p < 1 := by
    unfold chi
    rw [div_lt_one (by linarith)]
    linarith
  have h := max_lt (P10.initializationExponent_lt_one hp) hchi
  unfold gaugeExponent
  linarith

theorem sourceDesign_balance {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (H m L : ℕ)
    (hm : 4 ≤ m) (h : 2 * (L : ℝ) + 10 < (m : ℝ) * (1 - gaugeExponent p)) :
    2 * (L : ℝ) + 10 < (((sourceDesign p g o H m).candidates : ℕ) : ℝ) *
      (1 - (sourceDesign p g o H m).gaugeExponent) := by
  have hc : ((sourceDesign p g o H m).candidates : ℕ) = m := by
    show max 4 m = m
    omega
  rw [hc]
  exact h

/-! ### The bound on one run -/

variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem ofReal_sum_two (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal a + ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  rw [← ENNReal.ofReal_add ha ha, two_mul]

/-- **The cut-event complement on one run.** -/
theorem cut_compl_le {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hreg : I.Q F (regular hPF hp hMoment hμ I) = 1)
    (hcut : ∀ o, I.Q F (sourceCutEvent hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      ((I.n : ℕ) ^ (I.plan.lengthPower + 5)) (fineAt hPF hp hMoment hμ I o).lam)ᶜ ≤
        ENNReal.ofReal (1 / 32))
    (hmet : ∀ o, P (metricAt hPF hp hMoment hμ I o)ᶜ ≤
      ENNReal.ofReal (1 / (16 * ((I.plan.links : ℕ) : ℝ)))) :
    I.Q F (cutAt hPF hp hMoment hμ I)ᶜ ≤ ENNReal.ofReal (1 / 8) := by
  have hreg0 : I.Q F (regular hPF hp hMoment hμ I)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_toMeasurable _ _).compl).2 hreg
  have hcutU : I.Q F (⋂ o : Fin 2, sourceCutEvent hPF hp hMoment hμ
      (designAt hPF hp hMoment hμ I o) I o ((I.n : ℕ) ^ (I.plan.lengthPower + 5))
      (fineAt hPF hp hMoment hμ I o).lam)ᶜ ≤ ENNReal.ofReal (1 / 16) := by
    rw [compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    refine (add_le_add (hcut 0) (hcut 1)).trans_eq ?_
    rw [ofReal_sum_two _ (by norm_num)]
    norm_num
  have hL : (0 : ℝ) < ((I.plan.links : ℕ) : ℝ) := by exact_mod_cast (I.plan.links).pos
  have hmetU : I.Q F (⋂ a, templateEnv I a ⁻¹'
      (toMeasurable P (metricAt hPF hp hMoment hμ I (Links.templateOrientation I a))ᶜ)ᶜ)ᶜ ≤
        ENNReal.ofReal (1 / 16) := by
    rw [compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hterm : ∀ a, I.Q F (templateEnv I a ⁻¹'
        (toMeasurable P (metricAt hPF hp hMoment hμ I (Links.templateOrientation I a))ᶜ)ᶜ)ᶜ ≤
          ENNReal.ofReal (1 / (16 * ((I.plan.links : ℕ) : ℝ))) := by
      intro a
      rw [← preimage_compl, compl_compl, ← Measure.map_apply (measurable_templateEnv I a)
        (measurableSet_toMeasurable _ _), map_templateEnv hPF I a, measure_toMeasurable]
      exact hmet _
    refine (Finset.sum_le_sum fun a _ => hterm a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  unfold cutAt
  rw [compl_inter, compl_inter]
  calc I.Q F ((regular hPF hp hMoment hμ I)ᶜ ∪ (⋂ o : Fin 2, sourceCutEvent hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o ((I.n : ℕ) ^ (I.plan.lengthPower + 5))
        (fineAt hPF hp hMoment hμ I o).lam)ᶜ ∪ (⋂ a, templateEnv I a ⁻¹'
        (toMeasurable P (metricAt hPF hp hMoment hμ I (Links.templateOrientation I a))ᶜ)ᶜ)ᶜ)
      ≤ I.Q F (regular hPF hp hMoment hμ I)ᶜ + I.Q F (⋂ o : Fin 2, sourceCutEvent hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o ((I.n : ℕ) ^ (I.plan.lengthPower + 5))
        (fineAt hPF hp hMoment hμ I o).lam)ᶜ + I.Q F (⋂ a, templateEnv I a ⁻¹'
        (toMeasurable P (metricAt hPF hp hMoment hμ I (Links.templateOrientation I a))ᶜ)ᶜ)ᶜ :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ 0 + ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16) :=
        add_le_add (add_le_add hreg0.le hcutU) hmetU
    _ = ENNReal.ofReal (1 / 8) := by
        rw [zero_add, ofReal_sum_two _ (by norm_num)]
        norm_num

/-! ### The threshold -/

/-- **The common cut event, uniformly in the threshold**, from the cut-event thresholds, the regular
event and the metric bound. -/
theorem cut_uniform_of
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (N : (f : FlatFace μ) → Request ((orderedData hPF hp hMoment hμ).schedule.constants f) →
      Fin 2 → (f' : FlatFace μ) → Plan f' → ℝ → ℕ)
    (hcut : ∀ (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
      (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2),
      Closure.Improvement.Side I →
      100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ) →
      N I.f I.request o I.f I.plan I.C ≤ (I.n : ℕ) →
      I.Q F (sourceCutEvent hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        ((I.n : ℕ) ^ (I.plan.lengthPower + 5)) (fineAt hPF hp hMoment hμ I o).lam)ᶜ ≤
          ENNReal.ofReal (1 / 32))
    (hreg : ∀ (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
      (I : Run P p (sourceSchedule hPF hp hMoment hμ t)),
      PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) →
      100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ) →
      I.Q F (regular hPF hp hMoment hμ I) = 1)
    (hmet : UniformBounds
      fun (x : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
        (I : Run P p (withThreshold (orderedData hPF hp hMoment hμ).schedule.constants
          (orderedData hPF hp hMoment hμ).schedule.plan x)) =>
      ∀ o : Fin 2, P (metricAt hPF hp hMoment hμ I o)ᶜ ≤
        ENNReal.ofReal (1 / (16 * ((I.plan.links : ℕ) : ℝ)))) :
    UniformBounds
      fun (x : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
        (I : Run P p (withThreshold (orderedData hPF hp hMoment hμ).schedule.constants
          (orderedData hPF hp hMoment hμ).schedule.plan x)) =>
      I.Q F (cutAt hPF hp hMoment hμ I)ᶜ ≤ ENNReal.ofReal (1 / 8) := by
  obtain ⟨b1, hb1⟩ := hmet
  let t₀ := (orderedData hPF hp hMoment hμ).schedule.threshold
  let Nb : (f : FlatFace μ) → Request ((orderedData hPF hp hMoment hμ).schedule.constants f) →
      ℝ → ℕ+ := fun f r C =>
    ⟨max (N f r 0 f ((orderedData hPF hp hMoment hμ).schedule.plan f r) C)
      (N f r 1 f ((orderedData hPF hp hMoment hμ).schedule.plan f r) C) + 1, Nat.succ_pos _⟩
  refine ⟨fun f r C c₀ hC hc₀ => ((b1 f r C c₀ hC hc₀).1 * (t₀ f r C c₀ hC hc₀).1,
    max (max (b1 f r C c₀ hC hc₀).2 (t₀ f r C c₀ hC hc₀).2) (Nb f r C)), ?_⟩
  intro t I hd hl
  have hd1 : ((b1 I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣ (I.n : ℕ) :=
    (show ((b1 I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣
      ((b1 I.f I.request I.C I.c₀ I.hC I.hc₀).1 * (t₀ I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ+)
      from ⟨_, rfl⟩).trans hd
  have hd0 : ((t₀ I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣ (I.n : ℕ) :=
    (show ((t₀ I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣
      ((b1 I.f I.request I.C I.c₀ I.hC I.hc₀).1 * (t₀ I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ+)
      from ⟨_, Nat.mul_comm _ _⟩).trans hd
  have hl1 : (b1 I.f I.request I.C I.c₀ I.hC I.hc₀).2 ≤ I.n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl0 : (t₀ I.f I.request I.C I.c₀ I.hC I.hc₀).2 ≤ I.n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hlN : ((Nb I.f I.request I.C : ℕ+) : ℕ) ≤ (I.n : ℕ) :=
    PNat.coe_le_coe _ _ |>.2 ((le_max_right _ _).trans hl)
  have hside : Closure.Improvement.Side I :=
    Proofs.PilotAssembly.side_of_ordered hPF hp hMoment hμ hnumeric.2.2.2.1 I hd0 hl0
  have hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ) :=
    hnumeric.2.2.2.2.1 (Proofs.PilotAssembly.orderedRun hPF hp hMoment hμ I hd0 hl0)
  have hN : ∀ o, N I.f I.request o I.f I.plan I.C ≤ (I.n : ℕ) := by
    intro o
    have h : max (N I.f I.request 0 I.f I.plan I.C) (N I.f I.request 1 I.f I.plan I.C) + 1 ≤
        (I.n : ℕ) := hlN
    fin_cases o
    · exact (le_max_left _ _).trans (Nat.le_of_succ_le h)
    · exact (le_max_right _ _).trans (Nat.le_of_succ_le h)
  exact cut_compl_le hPF hp hMoment hμ I (hreg t I hside.local_side.divisible hfine)
    (fun o => hcut t I o hside hfine (hN o)) (hb1 t I hd1 hl1)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
