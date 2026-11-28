/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Average
public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Lines

/-! # The finite packing laws and their estimates -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory ProbabilityTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.Packing

def pathLength (n : ℕ) : ℕ := (box n).card

def selectedFamily (n : ℕ) : Config → Family :=
  Classical.choose (exists_measurable_maximizer n (pathLength n))

theorem measurable_selectedFamily (n : ℕ) : Measurable (selectedFamily n) :=
  (Classical.choose_spec (exists_measurable_maximizer n (pathLength n))).1

theorem selectedFamily_spec (n : ℕ) (ω : Config) :
    (selectedFamily n ω).1 = finitePacking ω n (pathLength n) ∧
      IsPacking ω n (pathLength n) (selectedFamily n ω) :=
  (Classical.choose_spec (exists_measurable_maximizer n (pathLength n))).2 ω

def selectedField (n : ℕ) (ω : Config) : Field := familyField (selectedFamily n ω)

theorem measurable_selectedField (n : ℕ) : Measurable (selectedField n) :=
  measurable_from_top.comp (measurable_selectedFamily n)

def packingLaw (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ) : ProbabilityMeasure State :=
  averagePM P (measurable_selectedField n) (2 * n)

theorem packingLaw_fst {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) (n : ℕ) :
    (packingLaw P n : Measure State).map Prod.fst = P :=
  map_fst_average hP (measurable_selectedField n) _

theorem packingLaw_outUnique (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ) (x : Vertex) :
    (packingLaw P n : Measure State) {ξ | OutUnique ξ.2 x} = 1 := by
  apply average_eq_one P (measurable_selectedField n) _ (isClopen_outUnique x).isClosed.measurableSet
  intro z _ ω
  apply (outUnique_translate z x (ω, selectedField n ω)).2
  exact outUnique_familyField (selectedFamily_spec n ω).2 _

theorem packingLaw_inUnique (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ) (x : Vertex) :
    (packingLaw P n : Measure State) {ξ | InUnique ξ.2 x} = 1 := by
  apply average_eq_one P (measurable_selectedField n) _ (isClopen_inUnique x).isClosed.measurableSet
  intro z _ ω
  apply (inUnique_translate z x (ω, selectedField n ω)).2
  exact inUnique_familyField (selectedFamily_spec n ω).2 _

theorem packingLaw_geodesic (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ)
    {u v : Vertex} (p : grid.Walk u v) :
    (packingLaw P n : Measure State) {ξ | Follows ξ.2 p → IsGeodesic ξ.1 p} = 1 := by
  apply average_eq_one P (measurable_selectedField n) _
    (isClosed_follows_imp_geodesic p).measurableSet
  intro z _ ω
  exact directedGeodesics_translate z (directedGeodesics_familyField (selectedFamily_spec n ω).2)
    u v p

theorem card_unbalanced_translate_le (f : Family) (S : Finset Vertex) (x : Vertex) :
    (S.filter fun z => ¬ Balanced (familyField f) (x + z)).card ≤ 2 * f.1 := by
  have hm : ∀ z ∈ S.filter (fun z => ¬ Balanced (familyField f) (x + z)),
      x + z ∈ endpoints f := by
    intro z hz
    by_contra hn
    exact (Finset.mem_filter.1 hz).2 (balanced_familyField hn)
  have hi : Set.InjOn (fun z => x + z) (S.filter fun z => ¬ Balanced (familyField f) (x + z)) :=
    fun _ _ _ _ h => add_left_cancel h
  exact (Finset.card_le_card_of_injOn _ hm hi).trans (card_endpoints f)

theorem packingLaw_unbalanced_le (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ) (x : Vertex) :
    ((packingLaw P n : Measure State) {ξ | ¬ Balanced ξ.2 x}).toReal ≤ 16 / ((n : ℝ) + 1) := by
  have hA : MeasurableSet {ξ : State | ¬ Balanced ξ.2 x} := by
    simpa only [compl_ofPred] using (isClopen_balanced x).compl.isClosed.measurableSet
  rw [show (packingLaw P n : Measure State) = average P (selectedField n) (2 * n) from rfl,
    average_real_apply P (measurable_selectedField n) _ hA]
  have hb ω : (((box (2 * n)).filter fun z =>
      atTranslate (selectedField n) z ω ∈ {ξ | ¬ Balanced ξ.2 x}).card : ℝ) ≤ 16 * (n + 1) := by
    have he : ((box (2 * n)).filter fun z =>
        atTranslate (selectedField n) z ω ∈ {ξ | ¬ Balanced ξ.2 x}) =
        (box (2 * n)).filter fun z => ¬ Balanced (familyField (selectedFamily n ω)) (x + z) := by
      ext z
      simp only [Finset.mem_filter, mem_ofPred_eq, atTranslate, balanced_translate, selectedField]
    rw [he]
    have hh := (card_unbalanced_translate_le (selectedFamily n ω) (box (2 * n)) x).trans
      (Nat.mul_le_mul_left 2 (size_le_boundary (selectedFamily_spec n ω).2 le_rfl))
    have hh' : ((box (2 * n)).filter fun z =>
        ¬ Balanced (familyField (selectedFamily n ω)) (x + z)).card ≤ 16 * (n + 1) := by
      omega
    exact_mod_cast hh'
  have hi : (∫ ω, (((box (2 * n)).filter fun z =>
      atTranslate (selectedField n) z ω ∈ {ξ | ¬ Balanced ξ.2 x}).card : ℝ) ∂P) ≤
      16 * ((n : ℝ) + 1) := by
    simpa using
      integral_mono_of_nonneg (μ := P) (ae_of_all _ fun _ => Nat.cast_nonneg _)
        (integrable_const (16 * ((n : ℝ) + 1))) (ae_of_all _ hb)
  have hc : ((box (2 * n)).card : ℝ)⁻¹ * (16 * ((n : ℝ) + 1)) ≤ 16 / ((n : ℝ) + 1) := by
      rw [card_box]
      push_cast
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
      rw [inv_mul_eq_div, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (2 * n) + 1) ^ 2)).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound := mul_le_mul_of_nonneg_left hi (by positivity :
    (0 : ℝ) ≤ ((box (2 * n)).card : ℝ)⁻¹)
  simpa only [mem_ofPred_eq] using hbound.trans hc

theorem packingLaw_occupation_bound (P : Measure Config) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) :
    (∫ ω, (rayPacking ω n : ℝ) ∂P) / n ≤
      25 * ((packingLaw P n : Measure State) {ξ | 0 ∈ occupied ξ.2}).toReal := by
  have hL : n ≤ pathLength n := by rw [pathLength, card_box]; nlinarith
  have hb ω : (n : ℝ) * rayPacking ω n ≤ (((box (2 * n)).filter fun z =>
      atTranslate (selectedField n) z ω ∈ {ξ | 0 ∈ occupied ξ.2}).card : ℝ) := by
    have he : ((box (2 * n)).filter fun z =>
        atTranslate (selectedField n) z ω ∈ {ξ | 0 ∈ occupied ξ.2}) =
        (box (2 * n)).filter fun z => z ∈ occupied (familyField (selectedFamily n ω)) := by
      ext z
      simp only [Finset.mem_filter, mem_ofPred_eq, atTranslate, occupied_translate, zero_add,
        selectedField]
    rw [he]
    exact_mod_cast (Nat.mul_le_mul_left n (rayPacking_le_finitePacking ω n (pathLength n) le_rfl)).trans
      (by rw [← (selectedFamily_spec n ω).1];
          exact occupation_lower_bound (selectedFamily_spec n ω).2 hL)
  have hint := integrable_count P (box (2 * n))
    (fun z => atTranslate (selectedField n) z ⁻¹' {ξ | 0 ∈ occupied ξ.2})
    (fun z => (measurable_atTranslate (measurable_selectedField n) z)
      (isClopen_occupied 0).isClosed.measurableSet)
  have hi : (n : ℝ) * (∫ ω, (rayPacking ω n : ℝ) ∂P) ≤
      ∫ ω, (((box (2 * n)).filter fun z =>
        atTranslate (selectedField n) z ω ∈ {ξ | 0 ∈ occupied ξ.2}).card : ℝ) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hint (ae_of_all _ hb)
  have hm := average_real_apply P (measurable_selectedField n) (2 * n)
    (isClopen_occupied 0).isClosed.measurableSet
  change ((packingLaw P n : Measure State) {ξ | 0 ∈ occupied ξ.2}).toReal = _ at hm
  have hc : (0 : ℝ) < (box (2 * n)).card := by exact_mod_cast Nat.pos_of_ne_zero (box_card_ne_zero _)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (∫ ω, (((box (2 * n)).filter fun z =>
        atTranslate (selectedField n) z ω ∈ {ξ | 0 ∈ occupied ξ.2}).card : ℝ) ∂P) =
      (box (2 * n)).card * ((packingLaw P n : Measure State) {ξ | 0 ∈ occupied ξ.2}).toReal := by
    rw [hm, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [he] at hi
  have hcard : ((box (2 * n)).card : ℝ) ≤ 25 * (n : ℝ) ^ 2 := by
    rw [card_box]
    push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  apply (div_le_iff₀ hp).2
  have hi' := hi.trans (mul_le_mul_of_nonneg_right hcard ENNReal.toReal_nonneg)
  apply (mul_le_mul_iff_right₀ hp).1
  convert hi' using 1
  ring

end AhlbergHoffman.A2.PartC.Packing
