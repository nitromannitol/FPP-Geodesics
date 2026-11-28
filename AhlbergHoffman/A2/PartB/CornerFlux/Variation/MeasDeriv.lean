/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Rat

/-! # Joint measurability of the time derivative

For a function of `(ω, t)` that is jointly measurable and continuous in `t`, the
derivative in `t` is jointly measurable. Differentiability is tested by a Cauchy
condition on rational increments, which is possible because of continuity in `t`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The difference quotient of `g` at `x` with increment `h`. -/
noncomputable def diffQuot (g : ℝ → ℝ) (x h : ℝ) : ℝ := h⁻¹ * (g (x + h) - g x)

theorem exists_rat_eventually {P : ℝ → Prop} {u : ℝ} (h : ∀ᶠ r in 𝓝 u, P r) :
    ∃ q : ℚ, P q := by
  have hu : u ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
    rw [Rat.denseRange_cast.closure_eq]
    exact mem_univ u
  obtain ⟨_, hr, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.mp hu _ h
  exact ⟨q, hr⟩

theorem continuousAt_diffQuot {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (diffQuot g x) u :=
  (continuousAt_inv₀ hu).mul ((hg.comp (continuous_const.add continuous_id)).sub
    continuous_const).continuousAt

/-- Differentiability of a continuous function is a Cauchy condition on rational increments. -/
theorem differentiableAt_iff_rat_cauchy {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    DifferentiableAt ℝ g x ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ h h' : ℚ,
      (h : ℝ) ≠ 0 → |(h : ℝ)| < 1 / ((m : ℝ) + 1) →
      (h' : ℝ) ≠ 0 → |(h' : ℝ)| < 1 / ((m : ℝ) + 1) →
      |diffQuot g x h - diffQuot g x h'| ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · intro hd
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt)
    intro n
    have hε : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht _ hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun h h' h0 hh h0' hh' => ?_⟩
    have a1 := hδ' (x := (h : ℝ)) h0 (by rw [Real.dist_eq, sub_zero]; exact hh.trans hm)
    have a2 := hδ' (x := (h' : ℝ)) h0' (by rw [Real.dist_eq, sub_zero]; exact hh'.trans hm)
    rw [Real.dist_eq, smul_eq_mul] at a1 a2
    change |diffQuot g x h - deriv g x| < _ at a1
    change |diffQuot g x h' - deriv g x| < _ at a2
    have : |diffQuot g x h - diffQuot g x h'| ≤
        |diffQuot g x h - deriv g x| + |diffQuot g x h' - deriv g x| := by
      rw [← abs_neg (diffQuot g x h' - deriv g x)]
      refine (abs_add_le _ _).trans' (le_of_eq ?_)
      congr 1
      ring
    have e : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    linarith only [this, a1, a2, e]
  · intro hc
    have hcauchy : Cauchy (map (diffQuot g x) (𝓝[≠] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨m, hm⟩ := hc n
      have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      refine ⟨diffQuot g x '' ({0}ᶜ ∩ Metric.ball 0 (1 / ((m : ℝ) + 1))),
        image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hδ)), ?_⟩
      rintro _ ⟨u, ⟨hu0, hu⟩, rfl⟩ _ ⟨v, ⟨hv0, hv⟩, rfl⟩
      have hu0' : u ≠ 0 := hu0
      have hv0' : v ≠ 0 := hv0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu hv
      have near (w : ℝ) (hw0 : w ≠ 0) (hw : |w| < 1 / ((m : ℝ) + 1)) :
          ∃ q : ℚ, (q : ℝ) ≠ 0 ∧ |(q : ℝ)| < 1 / ((m : ℝ) + 1) ∧
            dist (diffQuot g x q) (diffQuot g x w) < ε / 4 := by
        apply exists_rat_eventually (P := fun r => r ≠ 0 ∧ |r| < 1 / ((m : ℝ) + 1) ∧
            dist (diffQuot g x r) (diffQuot g x w) < ε / 4)
        refine (eventually_ne_nhds hw0).and ((?_ : ∀ᶠ r in 𝓝 w, |r| < _).and ?_)
        · exact (continuous_abs.tendsto w).eventually (gt_mem_nhds hw)
        · exact Metric.tendsto_nhds.mp (continuousAt_diffQuot hg x hw0) (ε / 4) (by positivity)
      obtain ⟨p, hp0, hp, hpu⟩ := near u hu0' hu
      obtain ⟨q, hq0, hq, hqv⟩ := near v hv0' hv
      have hpq := hm p q hp0 hp hq0 hq
      rw [Real.dist_eq] at hpu hqv ⊢
      have h1 : |diffQuot g x u - diffQuot g x v| ≤
          |diffQuot g x p - diffQuot g x u| + |diffQuot g x p - diffQuot g x q| +
            |diffQuot g x q - diffQuot g x v| := by
        calc _ = |(diffQuot g x p - diffQuot g x q) - (diffQuot g x p - diffQuot g x u) +
              (diffQuot g x q - diffQuot g x v)| := by congr 1; ring
          _ ≤ |(diffQuot g x p - diffQuot g x q) - (diffQuot g x p - diffQuot g x u)| +
              |diffQuot g x q - diffQuot g x v| := abs_add_le _ _
          _ ≤ (|diffQuot g x p - diffQuot g x q| + |diffQuot g x p - diffQuot g x u|) +
              |diffQuot g x q - diffQuot g x v| := by gcongr; exact abs_sub _ _
          _ = _ := by ring
      linarith only [h1, hpu, hqv, hpq, hn]
    obtain ⟨d, hd⟩ := CompleteSpace.complete hcauchy
    refine (hasDerivAt_iff_tendsto_slope_zero (f' := d)).mpr ?_ |>.differentiableAt
    simp only [smul_eq_mul]
    exact hd

/-- A jointly measurable function that is continuous in the second variable has a jointly
measurable derivative in that variable. -/
theorem measurable_deriv_of_continuous {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ}
    (hf : Measurable (fun p : Ω × ℝ => f p.1 p.2)) (hc : ∀ ω, Continuous (f ω)) :
    Measurable (fun p : Ω × ℝ => deriv (f p.1) p.2) := by
  let q : ℝ → Ω × ℝ → ℝ := fun h p => diffQuot (f p.1) p.2 h
  have hq (h : ℝ) : Measurable (q h) := by
    have h1 : Measurable fun p : Ω × ℝ => f p.1 (p.2 + h) :=
      hf.comp (measurable_fst.prodMk (measurable_snd.add_const h))
    exact measurable_const.mul (h1.sub hf)
  let D : Set (Ω × ℝ) := {p | DifferentiableAt ℝ (f p.1) p.2}
  have hD : MeasurableSet D := by
    have hset : D = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ h : ℚ, ⋂ h' : ℚ,
        {p : Ω × ℝ | ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1)) →
          |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} := by
      ext p
      simp only [D, mem_ofPred_eq, mem_iInter, mem_iUnion,
        differentiableAt_iff_rat_cauchy (hc p.1) p.2]
      refine forall_congr' fun n => exists_congr fun m => forall_congr' fun h =>
        forall_congr' fun h' => ?_
      tauto
    rw [hset]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      MeasurableSet.iInter fun h => MeasurableSet.iInter fun h' => ?_
    by_cases hh : ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1))
    · have : {p : Ω × ℝ | ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1)) →
          |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} =
          {p | |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} := by
        ext p
        simp only [mem_ofPred_eq]
        exact ⟨fun H => H hh, fun H _ => H⟩
      rw [this]
      exact measurableSet_le (continuous_abs.measurable.comp ((hq _).sub (hq _))) measurable_const
    · have : {p : Ω × ℝ | ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1)) →
          |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} = univ := by
        ext p
        simp only [mem_ofPred_eq, hh, false_imp_iff, mem_univ]
      rw [this]
      exact MeasurableSet.univ
  let g : ℕ → Ω × ℝ → ℝ := fun k p => if p ∈ D then q (1 / ((k : ℝ) + 1)) p else 0
  refine measurable_of_tendsto_metrizable (f := g) (fun k => ?_) ?_
  · exact Measurable.ite hD (hq _) measurable_const
  · refine tendsto_pi_nhds.mpr fun p => ?_
    by_cases hp : p ∈ D
    · simp only [g, hp, ite_true]
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hp.hasDerivAt
      have hs : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun k => ne_of_gt (by positivity)⟩
      simp only [smul_eq_mul] at ht
      exact ht.comp hs
    · simp only [g, hp, ite_false]
      rw [deriv_zero_of_not_differentiableAt hp]
      exact tendsto_const_nhds

end AhlbergHoffman.A2.PartB.CornerFlux
