/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Bypass
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tail of the cheapest of three edge-disjoint walks

Auxiliary lemmas for `integrable_min_walkCost_of_disjoint_edges`. For i.i.d. weights of law `F`, the cheapest
of three edge-disjoint walks with at most `L` edges exceeds `s` with probability at most `(L F(s / L, ∞))³`
(independence of the three costs, a union bound over the edges of each walk). If the minimum `Y` of the four
weights at the origin has a finite second moment, then `F(s, ∞)⁴ = P(Y > s) ≤ E Y² / s²` (Markov), so
`F(s, ∞)³ ≤ (E Y²)^{3/4} s^{-3/2}`, and the tail of the cheapest walk cost is `O(t^{-3/2})`, which is integrable
at infinity (`integrable_minCost3`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MinWalkCostIntegrableAux

/-! ### The real-variable core -/

/-- From `a⁴ ≤ C / r²` we get `a³ ≤ C^{3/4} r^{-3/2}`. -/
theorem pow_three_le_rpow {a C r : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hr : 0 < r)
    (h : a ^ 4 ≤ C / r ^ 2) : a ^ 3 ≤ C ^ (3 / 4 : ℝ) * r ^ (-(3 / 2) : ℝ) := by
  have h1 : a ^ 3 = (a ^ 4) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha, ← Real.rpow_natCast a 3]
    norm_num
  have h2 : (r ^ 2) ^ (3 / 4 : ℝ) = r ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num
  calc a ^ 3 = (a ^ 4) ^ (3 / 4 : ℝ) := h1
    _ ≤ (C / r ^ 2) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = C ^ (3 / 4 : ℝ) * r ^ (-(3 / 2) : ℝ) := by
      rw [Real.div_rpow hC (by positivity), h2, Real.rpow_neg hr.le, div_eq_mul_inv]

/-! ### The cheapest of three walks -/

section MinCost

variable {x y : ℤ × ℤ}

/-- The cost of the cheapest of three walks. -/
def minCost3 (γ : Fin 3 → grid.Walk x y) (ω : Config) : ℝ≥0 :=
  min (walkCost ω (γ 0)) (min (walkCost ω (γ 1)) (walkCost ω (γ 2)))

theorem lt_minCost3_iff (γ : Fin 3 → grid.Walk x y) (ω : Config) (s : ℝ≥0) :
    s < minCost3 γ ω ↔ ∀ i, s < walkCost ω (γ i) := by
  simp only [minCost3, lt_min_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

theorem measurable_minCost3 (γ : Fin 3 → grid.Walk x y) : Measurable (minCost3 γ) :=
  (Shape.measurable_walkCost _).min
    ((Shape.measurable_walkCost _).min (Shape.measurable_walkCost _))

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- **Tail of the cheapest of three edge-disjoint walks.** -/
theorem measure_lt_minCost3_le [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (γ : Fin 3 → grid.Walk x y)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Shape.walkEdgeSet (γ i)) (Shape.walkEdgeSet (γ j))) {L : ℕ}
    (hL : 0 < L) (hlen : ∀ i, (γ i).length ≤ L) (s : ℝ≥0) :
    P {ω | s < minCost3 γ ω} ≤ ((L : ℝ≥0∞) * F (Ioi (s / L))) ^ 3 := by
  have hset : {ω | s < minCost3 γ ω} = ⋂ i ∈ (Finset.univ : Finset (Fin 3)),
      {ω | s < walkCost ω (γ i)} := by
    ext ω
    simp [lt_minCost3_iff]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      MeasurableSet[cylinderEvents (Shape.walkEdgeSet (γ i))] {ω | s < walkCost ω (γ i)} :=
    fun i _ ↦ Shape.measurableSet_cylinderEvents_of_dependsOn
      (measurableSet_lt measurable_const (Shape.measurable_walkCost _))
      fun ω ω' h ↦ by simp only [Set.mem_ofPred_eq, Shape.dependsOn_walkCost (γ i) h]
  rw [hset, Shape.measure_biInter_eq_prod hP _ (fun i _ j _ hij ↦ hdisj i j hij) hmeas]
  have hL' : (0 : ℝ≥0) < L := by exact_mod_cast hL
  calc ∏ i ∈ (Finset.univ : Finset (Fin 3)), P {ω | s < walkCost ω (γ i)}
      ≤ ∏ _i ∈ (Finset.univ : Finset (Fin 3)), (L : ℝ≥0∞) * F (Ioi (s / L)) := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        have hsub : {ω | s < walkCost ω (γ i)} ⊆
            {ω | ((γ i).length : ℝ≥0) * (s / L) < walkCost ω (γ i)} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          refine lt_of_le_of_lt ?_ hω
          rw [mul_div_assoc', div_le_iff₀ hL', mul_comm s]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen i) (by positivity)
        refine (measure_mono hsub).trans ((Shape.measure_lt_walkCost_le hP _ _).trans ?_)
        gcongr
        exact_mod_cast hlen i
    _ = ((L : ℝ≥0∞) * F (Ioi (s / L))) ^ 3 := by simp

end MinCost

/-! ### The tail of a single weight -/

section SingleTail

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- The tail of the law of a weight is at most one (for the law of a probability measure on configurations). -/
theorem measure_Ioi_ne_top [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (r : ℝ≥0) :
    F (Ioi r) ≠ ∞ := by
  rw [← Shape.measure_lt_apply hP (hEdge 0) r]
  exact measure_ne_top P _

/-- **Markov for the minimum of four weights**: `F(r, ∞)³ ≤ (E Y²)^{3/4} r^{-3/2}`. -/
theorem toReal_measure_Ioi_pow_three_le [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (hmom : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) {r : ℝ≥0} (hr : 0 < r) :
    (F (Ioi r)).toReal ^ 3 ≤
      (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal ^ (3 / 4 : ℝ) * (r : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hmk : AEMeasurable (fun ω => (Shape.minEdge ω : ℝ≥0∞) ^ 2) P :=
    (Shape.measurable_minEdge.coe_nnreal_ennreal.pow_const 2).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmk ((r : ℝ≥0∞) ^ 2)
  have hsub : {ω : Config | r < Shape.minEdge ω} ⊆
      {ω | (r : ℝ≥0∞) ^ 2 ≤ (Shape.minEdge ω : ℝ≥0∞) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    gcongr
  have h1 : (r : ℝ≥0∞) ^ 2 * F (Ioi r) ^ 4 ≤ ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P := by
    have h0 : F (Ioi r) ^ 4 ≤ P {ω | (r : ℝ≥0∞) ^ 2 ≤ (Shape.minEdge ω : ℝ≥0∞) ^ 2} := by
      rw [← Shape.measure_lt_minEdge hP]
      exact measure_mono hsub
    exact le_trans (mul_le_mul' le_rfl h0) hmarkov
  have h2 := ENNReal.toReal_mono hmom.ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h2
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine pow_three_le_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg hr' ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [h2]

end SingleTail

/-! ### The tail of the cheapest walk -/

section Tail

variable {x y : ℤ × ℤ} {P : Measure Config} {F : Measure ℝ≥0}

/-- **Polynomial tail**: the cost of the cheapest of three edge-disjoint walks exceeds `t` with probability at
most `K t^{-3/2}`. -/
theorem exists_measure_lt_minCost3_le [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (hmom : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (γ : Fin 3 → grid.Walk x y)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Shape.walkEdgeSet (γ i)) (Shape.walkEdgeSet (γ j))) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t →
      P {ω | t < (minCost3 γ ω : ℝ)} ≤ ENNReal.ofReal (K * t ^ (-(3 / 2) : ℝ)) := by
  set L : ℕ := (γ 0).length + (γ 1).length + (γ 2).length + 1 with hLdef
  have hL : 0 < L := Nat.succ_pos _
  have hlen : ∀ i, (γ i).length ≤ L := by
    intro i
    fin_cases i
    · show (γ 0).length ≤ L
      omega
    · show (γ 1).length ≤ L
      omega
    · show (γ 2).length ≤ L
      omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set C : ℝ := (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal with hC
  refine ⟨(L : ℝ) ^ 3 * C ^ (3 / 4 : ℝ) / (L : ℝ) ^ (-(3 / 2) : ℝ), fun t ht => ?_⟩
  have hset : {ω : Config | t < (minCost3 γ ω : ℝ)} = {ω | t.toNNReal < minCost3 γ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact (Real.toNNReal_lt_iff_lt_coe ht.le).symm
  rw [hset]
  refine (measure_lt_minCost3_le hP γ hdisj hL hlen t.toNNReal).trans ?_
  have hs : 0 < t.toNNReal / L := by
    have : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
    positivity
  have hne := measure_Ioi_ne_top hP (t.toNNReal / L)
  have hcast : (((t.toNNReal / L : ℝ≥0)) : ℝ) = t / L := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ ht.le, NNReal.coe_natCast]
  have htail := toReal_measure_Ioi_pow_three_le hP hmom hs
  rw [hcast] at htail
  have hconv : ((L : ℝ≥0∞) * F (Ioi (t.toNNReal / L))) ^ 3 =
      ENNReal.ofReal (((L : ℝ) * (F (Ioi (t.toNNReal / L))).toReal) ^ 3) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hne]
  rw [hconv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : (t / L) ^ (-(3 / 2) : ℝ) = t ^ (-(3 / 2) : ℝ) / (L : ℝ) ^ (-(3 / 2) : ℝ) :=
    Real.div_rpow ht.le hL'.le _
  have hpos : 0 < (L : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hL' _
  calc ((L : ℝ) * (F (Ioi (t.toNNReal / L))).toReal) ^ 3
      = (L : ℝ) ^ 3 * (F (Ioi (t.toNNReal / L))).toReal ^ 3 := by ring
    _ ≤ (L : ℝ) ^ 3 * (C ^ (3 / 4 : ℝ) * (t / L) ^ (-(3 / 2) : ℝ)) := by
      gcongr
    _ = (L : ℝ) ^ 3 * C ^ (3 / 4 : ℝ) / (L : ℝ) ^ (-(3 / 2) : ℝ) * t ^ (-(3 / 2) : ℝ) := by
      rw [hdiv]
      field_simp

/-- **Integrability of the cheapest of three edge-disjoint walk costs.** -/
theorem integrable_minCost3 [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (hmom : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (γ : Fin 3 → grid.Walk x y)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Shape.walkEdgeSet (γ i)) (Shape.walkEdgeSet (γ j))) :
    Integrable (fun ω => ((minCost3 γ ω : ℝ≥0) : ℝ)) P := by
  obtain ⟨K, hK⟩ := exists_measure_lt_minCost3_le hP hmom γ hdisj
  have hmeas : Measurable fun ω => ((minCost3 γ ω : ℝ≥0) : ℝ) :=
    (measurable_minCost3 γ).coe_nnreal_real
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => NNReal.coe_nonneg _),
    lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun ω => NNReal.coe_nonneg _) hmeas.aemeasurable]
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := by
    intro t ht
    by_cases h : t ≤ 1
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (not_le.1 h)
  refine lt_of_le_of_lt (lintegral_mono_set hsplit) ?_
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) ?_
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · calc ∫⁻ t in Ioc (0 : ℝ) 1, P {ω | t < ((minCost3 γ ω : ℝ≥0) : ℝ)}
        ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, 1 := lintegral_mono fun t => prob_le_one
      _ < ∞ := by simp
  · have hint : Integrable (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ)) (volume.restrict (Ioi 1)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul K
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht => hK t (lt_trans one_pos ht))
      hint.lintegral_lt_top

end Tail

end AhlbergHoffman.Ordinary.MinWalkCostIntegrableAux
