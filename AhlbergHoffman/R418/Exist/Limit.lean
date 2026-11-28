/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.LawShift

/-!
# The existence proposition: the weak limit

For a weak subsequential limit `ν` of the averaged laws (`exists_tendsto_lawPM`):

* `measurePreserving_shiftX`, `measurePreserving_envOf`: `ν` is stationary with environment
  marginal `P`;
* `ae_constraints`: almost surely the weights are nonnegative, the cocycle is additive and bounded
  by the cost of every finite path, and every arrow is either absent or calibrated;
* `ae_arrow_le`: almost surely every vertex has an arrow;
* `integral_b_eq`: `E_ν b(0, z) = ρ(z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

variable {ρ : Plane →L[ℝ] ℝ} {P : Measure Config} {μ : PlaneNorm}

/-- The averaged law as a probability measure. -/
noncomputable def lawPM (ρ : Plane →L[ℝ] ℝ) (P : Measure Config) [IsProbabilityMeasure P]
    (n : ℕ) : ProbabilityMeasure Xsp :=
  ⟨lawN ρ P n, isProbabilityMeasure_lawN n⟩

@[simp] theorem coe_lawPM [IsProbabilityMeasure P] (n : ℕ) :
    ((lawPM ρ P n : ProbabilityMeasure Xsp) : Measure Xsp) = lawN ρ P n := rfl

/-- The averaged laws have a weakly convergent subsequence. -/
theorem exists_tendsto_lawPM [IsProbabilityMeasure P] (hρ : ρ ≠ 0) :
    ∃ (ν : ProbabilityMeasure Xsp) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => lawPM ρ P (φ k)) atTop (𝓝 ν) :=
  WeakLimit.exists_subseq_tendsto_pi _ fun i ε hε => lawN_tight hρ i ε hε

theorem tendsto_ofReal_div_atTop (a : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k => ENNReal.ofReal a / ENNReal.ofReal (φ k + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun k => a / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun k => ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity)]

section Limit

variable [IsProbabilityMeasure P] {ν : ProbabilityMeasure Xsp} {φ : ℕ → ℕ}

theorem measurePreserving_shiftX {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hφ : StrictMono φ)
    (hν : Tendsto (fun k => lawPM ρ P (φ k)) atTop (𝓝 ν)) (z : ℤ × ℤ) :
    MeasurePreserving (shiftX z) (ν : Measure Xsp) (ν : Measure Xsp) := by
  refine ⟨(continuous_shiftX z).measurable, ?_⟩
  have hε := tendsto_ofReal_div_atTop |ρ (toPlane z)| hφ
  have h := WeakLimit.map_eq_self_of_tendsto hν (continuous_shiftX z) hε
    (fun k A hA => lawN_preimage_shiftX_le hP (φ k) z hA)
  have := congrArg (fun m : ProbabilityMeasure Xsp => (m : Measure Xsp)) h
  simpa [ProbabilityMeasure.toMeasure_map] using this

theorem measurePreserving_envOf
    (hν : Tendsto (fun k => lawPM ρ P (φ k)) atTop (𝓝 ν)) :
    MeasurePreserving envOf (ν : Measure Xsp) P := by
  refine ⟨continuous_envOf.measurable, ?_⟩
  have h := WeakLimit.map_eq_of_tendsto hν continuous_envOf (κ := ⟨P, inferInstance⟩)
    (fun k => by
      apply Subtype.ext
      simp [ProbabilityMeasure.toMeasure_map, map_envOf_lawN])
  have := congrArg (fun m : ProbabilityMeasure Config => (m : Measure Config)) h
  simpa [ProbabilityMeasure.toMeasure_map] using this

/-- The cost of a walk, read off the weight coordinates. -/
def walkCostX (ξ : Xsp) {x y : ℤ × ℤ} (p : grid.Walk x y) : ℝ :=
  (p.darts.map fun d => ξ (wIdx ⟨d.edge, d.edge_mem⟩)).sum

theorem continuous_walkCostX {x y : ℤ × ℤ} (p : grid.Walk x y) :
    Continuous fun ξ : Xsp => walkCostX ξ p :=
  continuous_list_sum _ fun _ _ => continuous_apply _

theorem walkCostX_Ξ (t : ℝ) (ω : Config) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    walkCostX (Ξ ρ t ω) p = walkCost ω p := by
  rw [walkCostX, walkCost, NNReal.coe_list_sum, List.map_map]
  rfl

/-- The arrow constraint at `x`. -/
def ArrowOK (ξ : Xsp) (x : ℤ × ℤ) : Prop :=
  ξ (aIdx x) = 4 ∨ ∃ k : Fin 4, ξ (aIdx x) = (k : ℕ) ∧
    ξ (bIdx x (x + Planar.unitVec k)) = ξ (wIdx (nbrEdge x k))

theorem isClosed_arrowOK (x : ℤ × ℤ) : IsClosed {ξ : Xsp | ArrowOK ξ x} := by
  have : {ξ : Xsp | ArrowOK ξ x} = {ξ | ξ (aIdx x) = 4} ∪ ⋃ k : Fin 4,
      ({ξ : Xsp | ξ (aIdx x) = (k : ℕ)} ∩
        {ξ | ξ (bIdx x (x + Planar.unitVec k)) = ξ (wIdx (nbrEdge x k))}) := by
    ext ξ; simp [ArrowOK]
  rw [this]
  refine (isClosed_eq (continuous_apply _) continuous_const).union
    (isClosed_iUnion_of_finite fun k => ?_)
  exact (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_eq (continuous_apply _) (continuous_apply _))

theorem arrowOK_Ξ (hρ : ρ ≠ 0) (t : ℝ) (ω : Config) (x : ℤ × ℤ) : ArrowOK (Ξ ρ t ω) x := by
  by_cases hx : t ≤ ρ (toPlane x)
  · left
    simp [(arrowCode_eq_four_iff t ω x).2 hx]
  · right
    obtain ⟨k, hk, hval⟩ := hitE_eq_stepVal_arrowCode (ρ := ρ) ω hx
    refine ⟨k, by simp [hk], ?_⟩
    simp only [Ξ_bIdx, Ξ_wIdx, hit]
    rw [hval, stepVal, ENNReal.toReal_add ENNReal.coe_ne_top
      (hitE_ne_top (exists_lattice_ge hρ t) ω _), ENNReal.coe_toReal]
    ring

/-- **The closed constraints** hold almost surely for the limit. -/
theorem ae_constraints (hρ : ρ ≠ 0)
    (hν : Tendsto (fun k => lawPM ρ P (φ k)) atTop (𝓝 ν)) :
    ∀ᵐ ξ ∂(ν : Measure Xsp), (∀ e, 0 ≤ ξ (wIdx e)) ∧
      (∀ x y w, ξ (bIdx x w) = ξ (bIdx x y) + ξ (bIdx y w)) ∧
      (∀ x y (p : grid.Walk x y), |ξ (bIdx x y)| ≤ walkCostX ξ p) ∧ ∀ x, ArrowOK ξ x := by
  have h1 := WeakLimit.ae_forall_mem_of_tendsto hν (F := fun e : Edge => {ξ : Xsp | 0 ≤ ξ (wIdx e)})
    (fun e => isClosed_le continuous_const (continuous_apply _))
    (fun e => Eventually.of_forall fun k => lawN_eq_one_of_forall
      (isClosed_le continuous_const (continuous_apply _)).measurableSet
      fun t ω => by simp)
  have hc2 : ∀ q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), IsClosed
      {ξ : Xsp | ξ (bIdx q.1 q.2.2) = ξ (bIdx q.1 q.2.1) + ξ (bIdx q.2.1 q.2.2)} := fun q =>
    isClosed_eq (continuous_apply _) ((continuous_apply (bIdx q.1 q.2.1)).add
      (continuous_apply (bIdx q.2.1 q.2.2)))
  have h2 := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) =>
      {ξ : Xsp | ξ (bIdx q.1 q.2.2) = ξ (bIdx q.1 q.2.1) + ξ (bIdx q.2.1 q.2.2)}) hc2
    (fun q => Eventually.of_forall fun k => lawN_eq_one_of_forall (hc2 q).measurableSet
      fun t ω => by simp only [mem_ofPred_eq, Ξ_bIdx]; ring)
  have h3 := WeakLimit.ae_forall_mem_of_tendsto hν
    (F := fun q : Σ (x : ℤ × ℤ) (y : ℤ × ℤ), grid.Walk x y =>
      {ξ : Xsp | |ξ (bIdx q.1 q.2.1)| ≤ walkCostX ξ q.2.2})
    (fun q => isClosed_le ((continuous_apply _).abs) (continuous_walkCostX _))
    (fun q => Eventually.of_forall fun k => lawN_eq_one_of_forall
      (isClosed_le ((continuous_apply _).abs) (continuous_walkCostX _)).measurableSet
      fun t ω => by
        simp only [mem_ofPred_eq, Ξ_bIdx, walkCostX_Ξ]
        exact (abs_hit_sub_le hρ t ω _ _).trans (by exact_mod_cast Glue.passageTime_le ω _))
  have h4 := WeakLimit.ae_forall_mem_of_tendsto hν (F := fun x : ℤ × ℤ => {ξ : Xsp | ArrowOK ξ x})
    isClosed_arrowOK
    (fun x => Eventually.of_forall fun k => lawN_eq_one_of_forall
      (isClosed_arrowOK x).measurableSet fun t ω => arrowOK_Ξ hρ t ω x)
  filter_upwards [h1, h2, h3, h4] with ξ h1 h2 h3 h4
  exact ⟨h1, fun x y w => h2 (x, y, w), fun x y p => h3 ⟨x, y, p⟩, h4⟩

/-- Almost surely every vertex has an arrow. -/
theorem ae_arrow_le (hφ : StrictMono φ)
    (hν : Tendsto (fun k => lawPM ρ P (φ k)) atTop (𝓝 ν)) :
    ∀ᵐ ξ ∂(ν : Measure Xsp), ∀ x, ξ (aIdx x) ≤ 3 := by
  refine ae_all_iff.2 fun x => ?_
  have hopen : IsOpen {ξ : Xsp | (3 : ℝ) < ξ (aIdx x)} := isOpen_lt continuous_const (continuous_apply _)
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hopen
  have hlim := tendsto_ofReal_div_atTop |ρ (toPlane x)| hφ
  have h0 : (ν : Measure Xsp) {ξ | (3 : ℝ) < ξ (aIdx x)} = 0 := by
    refine le_antisymm (hle.trans ?_) bot_le
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k => lawN_arrow_gt_le (φ k) x)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ξ hξ
  simpa using hξ

omit [IsProbabilityMeasure P] in
/-- Uniformly small tails of an integrable random variable. -/
theorem exists_lintegral_ofReal_sub_le {Y : Config → ℝ} (hY : Integrable Y P) {ε : ℝ}
    (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∫⁻ ω, ENNReal.ofReal (Y ω - M) ∂P ≤ ENNReal.ofReal ε := by
  have hlim : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Y ω - n) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun ω => ENNReal.ofReal (Y ω))
      (fun n => (hY.aemeasurable.sub_const _).ennreal_ofReal)
      (fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)) ?_ (ae_of_all _ fun ω => ?_)
    · refine ne_top_of_le_ne_top hY.2.ne (lintegral_mono fun ω => ?_)
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈Y ω⌉₊) fun n hn => ?_
      have : Y ω ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact ENNReal.ofReal_of_nonpos (by linarith)
  rw [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

/-- **The mean of the limit cocycle**: `E_ν b(0, z) = ρ(z)`. -/
theorem integral_b_eq (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ) (hρ : IsSupporting μ ρ)
    (hφ : StrictMono φ) (hν : Tendsto (fun k => lawPM ρ P (φ k)) atTop (𝓝 ν)) (z : ℤ × ℤ) :
    Integrable (fun ξ : Xsp => ξ (bIdx 0 z)) (ν : Measure Xsp) ∧
      ∫ ξ, ξ (bIdx 0 z) ∂(ν : Measure Xsp) = ρ (toPlane z) := by
  have hρ0 := ne_zero_of_isSupporting hρ
  have hui : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∫⁻ ξ, ENNReal.ofReal (|ξ (bIdx 0 z)| - M)
      ∂((lawPM ρ P (φ k) : ProbabilityMeasure Xsp) : Measure Xsp) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := exists_lintegral_ofReal_sub_le
      (integrable_passageTime_of_assumptionA1 hP 0 z) hε
    exact ⟨M, hM0, fun k => (lintegral_lawN_b_le hρ0 (φ k) z M).trans hM⟩
  obtain ⟨hint, hlim⟩ := WeakLimit.tendsto_integral_of_tendsto_of_uniformIntegrable hν
    (continuous_apply (bIdx 0 z)) hui
  refine ⟨hint, tendsto_nhds_unique hlim ?_⟩
  have h := (tendsto_average_meanHit_sub hP hμ hρ (ρ (toPlane z))).comp
    ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, coe_lawPM, integral_lawN_b hP hρ0, Nat.cast_add, Nat.cast_one]

end Limit

end AhlbergHoffman.R418.Exist
