/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.PeierlsCountAux
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Peierls estimates with a strict majority of heavy edges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.HeavyEdgesAux

open Bigeo.Part1

noncomputable def heavyCount (ω : Config) (h : ℝ≥0) {u v : ℤ × ℤ}
    (p : grid.Walk u v) : ℕ :=
  (walkEdgeList p).countP (fun e => decide (h < ω e))

theorem heavyCount_eq_countP (ω : Config) (h : ℝ≥0) {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    heavyCount ω h p = (walkEdgeList p).countP (fun e => decide (h < ω e)) := rfl

theorem exists_light_subset (ω : Config) (b₀ : ℝ≥0) (T : Finset Edge) (j : ℕ)
    (hT : T.card = j) (h : 2 * (T.filter fun e => b₀ < ω e).card ≤ j) :
    ∃ S ∈ T.powersetCard ((j + 1) / 2), ∀ e ∈ S, ω e ≤ b₀ := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun e => b₀ < ω e)
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := T.filter fun e => ¬ b₀ < ω e)
    (n := (j + 1) / 2) (by omega)
  refine ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans (Finset.filter_subset _ _), hc⟩,
    fun e he => ?_⟩
  exact not_lt.1 (Finset.mem_filter.1 (hS he)).2

theorem measure_forall_le {P : Measure Config} {F : Measure ℝ≥0}
    (hP : IsIIDWeights P F) (b₀ : ℝ≥0) (S : Finset Edge) :
    P {ω : Config | ∀ e ∈ S, ω e ≤ b₀} = F (Iic b₀) ^ S.card := by
  have h : {ω : Config | ∀ e ∈ S, ω e ≤ b₀} =
      ⋂ e ∈ S, (fun ω : Config => ω e) ⁻¹' Iic b₀ := by ext ω; simp
  rw [h, hP.1.measure_inter_preimage_eq_mul S (fun e _ => measurableSet_Iic)]
  rw [Finset.prod_congr rfl (fun e _ => ?_), Finset.prod_const]
  rw [← Measure.map_apply_of_aemeasurable (hP.2 e).aemeasurable measurableSet_Iic,
    (hP.2 e).map_eq]

theorem measure_fewHeavy_le {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F)
    (b₀ : ℝ≥0) {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : p.IsPath) :
    P {ω : Config | 2 * heavyCount ω b₀ p ≤ p.length} ≤
      2 ^ p.length * F (Iic b₀) ^ ((p.length + 1) / 2) := by
  set T : Finset Edge := (walkEdgeList p).toFinset with hTdef
  have hcard : T.card = p.length := by
    rw [hTdef, List.toFinset_card_of_nodup (nodup_walkEdgeList hp), length_walkEdgeList]
  have hsub : {ω : Config | 2 * heavyCount ω b₀ p ≤ p.length} ⊆
      ⋃ S ∈ T.powersetCard ((p.length + 1) / 2), {ω : Config | ∀ e ∈ S, ω e ≤ b₀} := by
    intro ω hω
    have hc : heavyCount ω b₀ p = (T.filter fun e => b₀ < ω e).card := by
      rw [heavyCount_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((nodup_walkEdgeList hp).filter _)]
      congr 1
      ext e
      simp [hTdef]
    have := exists_light_subset ω b₀ T p.length hcard (by rw [← hc]; exact hω)
    obtain ⟨S, hS, hlow⟩ := this
    exact mem_biUnion hS hlow
  calc P {ω : Config | 2 * heavyCount ω b₀ p ≤ p.length}
      ≤ P (⋃ S ∈ T.powersetCard ((p.length + 1) / 2), {ω : Config | ∀ e ∈ S, ω e ≤ b₀}) :=
        measure_mono hsub
    _ ≤ ∑ S ∈ T.powersetCard ((p.length + 1) / 2), P {ω : Config | ∀ e ∈ S, ω e ≤ b₀} :=
        measure_biUnion_finset_le _ _
    _ = ∑ S ∈ T.powersetCard ((p.length + 1) / 2), F (Iic b₀) ^ ((p.length + 1) / 2) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [measure_forall_le hP, (Finset.mem_powersetCard.1 hS).2]
    _ = ((p.length.choose ((p.length + 1) / 2) : ℕ) : ℝ≥0∞) * F (Iic b₀) ^ ((p.length + 1) / 2) := by
        rw [Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
    _ ≤ 2 ^ p.length * F (Iic b₀) ^ ((p.length + 1) / 2) := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _

def heavyBad (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) : Set Config :=
  {ω | ∃ (y : ℤ × ℤ) (p : grid.Walk x y), p.IsPath ∧ p.length = j ∧ 2 * heavyCount ω b₀ p ≤ j}

theorem heavyBad_eq (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) :
    heavyBad b₀ x j = ⋃ y ∈ peierlsBox x j, ⋃ p ∈ grid.finsetWalkLength j x y,
      ⋃ (_ : p.IsPath), {ω : Config | 2 * heavyCount ω b₀ p ≤ j} := by
  ext ω
  simp only [heavyBad, mem_ofPred_eq, mem_iUnion, SimpleGraph.mem_finsetWalkLength_iff,
    exists_prop]
  constructor
  · rintro ⟨y, p, hp, hl, h⟩
    refine ⟨y, ?_, p, hl, hp, h⟩
    rw [← hl]; exact mem_peierlsBox_of_walk p
  · rintro ⟨y, -, p, hl, hp, h⟩
    exact ⟨y, p, hp, hl, h⟩

/-- **The Peierls count from a vertex**: the probability that some simple path from `x` of length `j`
has at most `j/2` heavy edges is at most `8^j q^{⌈j/2⌉}`, where `q = F (Iic b₀)`. -/
theorem measure_heavyBad_le {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F)
    (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) :
    P (heavyBad b₀ x j) ≤ 8 ^ j * F (Iic b₀) ^ ((j + 1) / 2) := by
  set c : ℝ≥0∞ := 2 ^ j * F (Iic b₀) ^ ((j + 1) / 2) with hc
  have hpath : ∀ {y : ℤ × ℤ} (p : grid.Walk x y), p ∈ grid.finsetWalkLength j x y →
      P (⋃ (_ : p.IsPath), {ω : Config | 2 * heavyCount ω b₀ p ≤ j}) ≤ c := by
    intro y p hp
    have hl := SimpleGraph.mem_finsetWalkLength_iff.1 hp
    by_cases h : p.IsPath
    · simp only [h, iUnion_true]
      have := measure_fewHeavy_le hP b₀ p h
      rwa [hl] at this
    · simp [h]
  calc P (heavyBad b₀ x j)
      ≤ ∑ y ∈ peierlsBox x j, ∑ p ∈ grid.finsetWalkLength j x y,
          P (⋃ (_ : p.IsPath), {ω : Config | 2 * heavyCount ω b₀ p ≤ j}) := by
        rw [heavyBad_eq]
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ y ∈ peierlsBox x j, ∑ _p ∈ grid.finsetWalkLength j x y, c :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p hp => hpath p hp
    _ = (∑ y ∈ peierlsBox x j, ((grid.finsetWalkLength j x y).card : ℝ≥0∞)) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 ^ j * c := by
        gcongr
        have := CurvatureVariance.Infra.Kesten.sum_card_finsetWalkLength_le grid_degree_le j x
          (peierlsBox x j)
        exact_mod_cast this
    _ = 8 ^ j * F (Iic b₀) ^ ((j + 1) / 2) := by
        rw [hc, ← mul_assoc, ← mul_pow]; norm_num

theorem ae_eventually_heavy (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (h : ℝ≥0) (hq : F (Iic h) < 1 / 64) (a : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ heavyBad h a n := by
  set r : ℝ := (F (Iic h)).toReal with hr
  set s : ℝ := Real.sqrt r with hs
  have hfin : F (Iic h) ≠ ∞ := measure_ne_top _ _
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr64 : r < 1 / 64 := by
    have := (ENNReal.toReal_lt_toReal hfin (by simp)).2 hq
    simpa using this
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs8 : s < 1 / 8 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0
  have hϑ : 8 * s < 1 := by linarith
  have hgeo : Summable (fun n : ℕ => (8 * s) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hϑ
  have hbound (n : ℕ) : P (heavyBad h a n) ≤ ENNReal.ofReal ((8 * s) ^ n) := by
    refine (measure_heavyBad_le hP h a n).trans ?_
    have hq' : F (Iic h) = ENNReal.ofReal (s ^ 2) := by
      rw [hs2, hr, ENNReal.ofReal_toReal hfin]
    rw [hq', ← ENNReal.ofReal_pow (by positivity),
      show (8 : ℝ≥0∞) ^ n = ENNReal.ofReal ((8 : ℝ) ^ n) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs0 (by linarith : s ≤ 1) (by omega)) (by positivity)
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeo]
  exact ENNReal.ofReal_ne_top

end AhlbergHoffman.Ordinary.HeavyEdgesAux
