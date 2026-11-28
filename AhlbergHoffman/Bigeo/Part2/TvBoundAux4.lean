/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The law of a single raised coordinate

Proved one-coordinate measure computations for P2-11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

noncomputable def tv_raise (a : ℝ≥0) (c : ℝ) (t : ℝ≥0 × ℝ × ℝ≥0) : ℝ≥0 :=
  if t.1 ≤ a ∧ t.2.1 ≤ c then t.2.2 else t.1

theorem tv_raise_measurable (a : ℝ≥0) (c : ℝ) : Measurable (tv_raise a c) := by
  unfold tv_raise
  exact Measurable.ite
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const))
    (measurable_snd.comp measurable_snd) measurable_fst

noncomputable def tv_density (ν : Measure ℝ≥0) (a b : ℝ≥0) (c : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  (if t ≤ a then ENNReal.ofReal (1 - c) else 1) +
    ENNReal.ofReal c * ν (Iic a) * (ν (Ici b))⁻¹ * (Ici b).indicator (fun _ => 1) t

theorem tv_density_measurable (ν : Measure ℝ≥0) (a b : ℝ≥0) (c : ℝ) :
    Measurable (tv_density ν a b c) := by
  unfold tv_density
  exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).add
    (measurable_const.mul (measurable_const.indicator measurableSet_Ici))

theorem tv_uniform_Iic (c : ℝ) (hc1 : c ≤ 1) :
    volume.restrict (Icc (0 : ℝ) 1) (Iic c) = ENNReal.ofReal c := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have he : Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 c := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hxc, hx0, _⟩; exact ⟨hx0, hxc⟩
    · rintro ⟨hx0, hxc⟩; exact ⟨hxc, hx0, hxc.trans hc1⟩
  rw [he, Real.volume_Icc, sub_zero]

theorem tv_uniform_Ioi (c : ℝ) (hc0 : 0 ≤ c) :
    volume.restrict (Icc (0 : ℝ) 1) (Ioi c) = ENNReal.ofReal (1 - c) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have he : Ioi c ∩ Icc (0 : ℝ) 1 = Ioc c 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨hcx, _, hx1⟩; exact ⟨hcx, hx1⟩
    · rintro ⟨hcx, hx1⟩; exact ⟨hcx, hc0.trans hcx.le, hx1⟩
  rw [he, Real.volume_Ioc]

/-- Exact law, expressed without subtraction in the nonnegative density. -/
theorem tv_map_raise (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hb : ν (Ici b) ≠ 0) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (ν.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (cond ν (Ici b)))).map
      (tv_raise a c) = ν.withDensity (tv_density ν a b c) := by
  have hcond : IsProbabilityMeasure (cond ν (Ici b)) := cond_isProbabilityMeasure hb
  have hunif : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num⟩
  ext T hT
  rw [Measure.map_apply (tv_raise_measurable a c) hT, withDensity_apply _ hT]
  have hpre : tv_raise a c ⁻¹' T =
      ((T ∩ Ioi a) ×ˢ univ) ∪ ((T ∩ Iic a) ×ˢ (Ioi c ×ˢ univ)) ∪
        (Iic a ×ˢ (Iic c ×ˢ T)) := by
    ext ⟨x, u, z⟩
    by_cases hxa : x ≤ a <;> by_cases huc : u ≤ c <;>
      simp [tv_raise, hxa, huc, lt_of_not_ge]
  have hd1 : Disjoint ((T ∩ Ioi a) ×ˢ (univ : Set (ℝ × ℝ≥0)))
      ((T ∩ Iic a) ×ˢ (Ioi c ×ˢ (univ : Set ℝ≥0))) := by
    rw [Set.disjoint_left]
    rintro ⟨x, u, z⟩ ⟨⟨_, hax⟩, _⟩ ⟨⟨_, hxa⟩, _⟩
    exact (not_lt_of_ge hxa) hax
  have hd2 : Disjoint
      (((T ∩ Ioi a) ×ˢ (univ : Set (ℝ × ℝ≥0))) ∪
        ((T ∩ Iic a) ×ˢ (Ioi c ×ˢ (univ : Set ℝ≥0))))
      (Iic a ×ˢ (Iic c ×ˢ T)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, u, z⟩ (⟨⟨_, hax⟩, _⟩ | ⟨_, hcu, _⟩) ⟨hxa, huc, _⟩
    · exact (not_lt_of_ge hxa) hax
    · exact (not_lt_of_ge huc) hcu
  rw [hpre, measure_union hd2 (measurableSet_Iic.prod (measurableSet_Iic.prod hT)),
    measure_union hd1 ((hT.inter measurableSet_Iic).prod
      (measurableSet_Ioi.prod MeasurableSet.univ)),
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one,
    tv_uniform_Ioi c hc0, tv_uniform_Iic c hc1,
    cond_apply measurableSet_Ici]
  have hsplit : T = (T ∩ Iic a) ∪ (T ∩ Ioi a) := by
    ext x
    by_cases hx : x ≤ a <;> simp [hx, lt_of_not_ge]
  have hdis : Disjoint (T ∩ Iic a) (T ∩ Ioi a) := by
    exact disjoint_left.2 fun x hx hy => (not_lt_of_ge hx.2) hy.2
  have hbase : (∫⁻ x in T, if x ≤ a then ENNReal.ofReal (1 - c) else 1 ∂ν) =
      ENNReal.ofReal (1 - c) * ν (T ∩ Iic a) + ν (T ∩ Ioi a) := by
    conv_lhs => rw [hsplit, lintegral_union (hT.inter measurableSet_Ioi) hdis]
    have hlo : (∫⁻ x in T ∩ Iic a, if x ≤ a then ENNReal.ofReal (1 - c) else 1 ∂ν) =
        ENNReal.ofReal (1 - c) * ν (T ∩ Iic a) := by
      calc
        _ = ∫⁻ _ in T ∩ Iic a, ENNReal.ofReal (1 - c) ∂ν :=
          setLIntegral_congr_fun (hT.inter measurableSet_Iic) (fun x hx => by rw [ite_eq_left (show x ≤ a from hx.2)])
        _ = _ := by rw [setLIntegral_const]
    have hhi : (∫⁻ x in T ∩ Ioi a, if x ≤ a then ENNReal.ofReal (1 - c) else 1 ∂ν) =
        ν (T ∩ Ioi a) := by
      calc
        _ = ∫⁻ _ in T ∩ Ioi a, (1 : ℝ≥0∞) ∂ν :=
          setLIntegral_congr_fun (hT.inter measurableSet_Ioi)
            (fun x hx => by rw [ite_eq_right (not_le.2 (show a < x from hx.2))])
        _ = _ := by rw [setLIntegral_const, one_mul]
    rw [hlo, hhi]
  unfold tv_density
  rw [lintegral_add_left]
  · rw [hbase, lintegral_const_mul _ (measurable_const.indicator measurableSet_Ici),
      lintegral_indicator measurableSet_Ici, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Ici]
    simp only [inter_comm]
    ring
  · exact (Measurable.ite measurableSet_Iic measurable_const measurable_const)

end AhlbergHoffman.Bigeo.Part2
