/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.PartA.AncestryAux
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Finite ancestry

This file proves the finite ancestry lemma and the finite-ancestor clause of the canonical family theorem.

A compatible geodesic graph on a stationary extension `(Ω, Q, τ, π)` of `P` (`R418.IsStationaryExtension`,
`Core/Stationary.lean`) is an arrow field `d w : ℤ² → ℤ²` (displacements, `Core/Arrows.lean`), measurable in
`w`, covariant under the joint shifts, whose generated paths are geodesic rays.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

/-- **Unique predecessor with infinitely many ancestors**: almost surely every vertex with
infinitely many ancestors has exactly one arrow-predecessor with infinitely many ancestors. -/
theorem ae_existsUnique_infinite_predecessor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π) {d : Ω → ℤ × ℤ → ℤ × ℤ}
    (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) :
    ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Infinite →
      ∃! x, (ancestors (arrowPath (d w)) x).Infinite ∧ x + d w x = y := by
  exact ae_existsUnique_infinite_predecessor_aux hE hd hcov hgeo

/-- **Finite ancestry from coalescence**: under A2, if almost surely all rays of the
graph coalesce, then almost surely every vertex has finitely many ancestors. -/
theorem ae_finite_ancestors_of_coalesce {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π) {d : Ω → ℤ × ℤ → ℤ × ℤ}
    (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (hcoal : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)) :
    ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite := by
  classical
  let : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  let succ : Ω → ℤ × ℤ → ℤ × ℤ := fun w x => x + d w x
  let I : Ω → Set (ℤ × ℤ) := fun w => AhlbergHoffman.R418.Back.infAnc (succ w)
  let A : ℤ × ℤ → Set Ω := fun x => {w | x ∈ I w}
  have hsm : ∀ x, Measurable fun w => succ w x := by
    intro x
    exact measurable_const.add (hd x)
  have hImeas : ∀ x, MeasurableSet (A x) := by
    intro x
    exact AhlbergHoffman.R418.Back.measurableSet_mem_infAnc hsm x
  have hscov : ∀ᵐ w ∂Q, ∀ z x, succ (τ z w) x = succ w (x + z) - z := by
    filter_upwards [hcov] with w hw
    intro z x
    dsimp [succ]
    rw [hw z x]
    abel
  have hIcov : ∀ᵐ w ∂Q, ∀ z x, x ∈ I (τ z w) ↔ x + z ∈ I w := by
    filter_upwards [hscov] with w hw
    intro z x
    exact AhlbergHoffman.R418.Back.mem_infAnc_shift (fun u => hw z u) x
  have hpred : ∀ᵐ w ∂Q, ∀ y, y ∈ I w →
      ∃! x, x ∈ I w ∧ succ w x = y := by
    filter_upwards [ae_existsUnique_infinite_predecessor hE hd hcov hgeo] with w hw
    intro y hy
    have hy' : (ancestors (arrowPath (d w)) y).Infinite := by
      simpa [I, succ, ancestors_arrowPath_eq_anc, AhlbergHoffman.R418.Back.infAnc] using hy
    simpa [I, succ, ancestors_arrowPath_eq_anc,
      AhlbergHoffman.R418.Back.infAnc] using hw y hy'
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  obtain ⟨L, hlength⟩ := hP.linearGeodesicLength
  have hlength' : Tendsto (fun n : ℕ => P (BoxLengthEvent L n)) atTop (nhds 1) := by
    simpa [BoxLengthEvent] using hlength
  have hL : 0 ≤ L := by
    have hhalf : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (1 / 2 : ℝ) < P (BoxLengthEvent L n) :=
      hlength'.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨n, hn, hnpos⟩ := (hhalf.and (eventually_gt_atTop 0)).exists
    have hne : (BoxLengthEvent L n).Nonempty := by
      by_contra hempty
      have he : BoxLengthEvent L n = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        intro w hw
        exact hempty ⟨w, hw⟩)
      rw [he, measure_empty] at hn
      norm_num at hn
    obtain ⟨ω, hω⟩ := hne
    have hzero := hω (0, 0) (0, 0) (by norm_num) (by norm_num)
      (SimpleGraph.Walk.nil : grid.Walk (0, 0) (0, 0)) (by simp) (by
        rw [IsGeodesic, AhlbergHoffman.Shape.walkCost_nil,
          AhlbergHoffman.Shape.passageTime_self])
    simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero] at hzero
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    nlinarith
  have hAstationary : ∀ x : ℤ × ℤ, Q (A x) = Q (A (0, 0)) := by
    intro x
    have hset : A x =ᵐ[Q] (τ x) ⁻¹' A (0, 0) := by
      filter_upwards [hIcov] with w hw
      change (x ∈ I w) = ((0, 0) ∈ I (τ x w))
      have hpair : (0, 0) + x = x := by simp
      have hh : (0, 0) + x ∈ I w ↔ (0, 0) ∈ I (τ x w) := (hw x (0, 0)).symm
      rw [hpair] at hh
      exact propext hh
    rw [measure_congr hset]
    exact (hE.measurePreserving_act x).measure_preimage (hImeas (0, 0)).nullMeasurableSet
  have hbadP : Tendsto (fun n : ℕ => (P (BoxLengthEvent L n)ᶜ).toReal) atTop (nhds 0) := by
    have hreal : Tendsto (fun n : ℕ => (P (BoxLengthEvent L n)).toReal) atTop (nhds 1) := by
      exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hlength'
    have heq : ∀ n : ℕ,
        (P (BoxLengthEvent L n)ᶜ).toReal = 1 - (P (BoxLengthEvent L n)).toReal := by
      intro n
      rw [MeasureTheory.prob_compl_eq_one_sub (measurableSet_boxLengthEvent L n)]
      have hprob : P (BoxLengthEvent L n) ≤ 1 := by
        calc
          P (BoxLengthEvent L n) ≤ P Set.univ :=
            measure_mono (Set.subset_univ (BoxLengthEvent L n))
          _ = 1 := by simp
      rw [ENNReal.toReal_sub_of_le hprob (by simp)]
      simp
    rw [show (fun n : ℕ => (P (BoxLengthEvent L n)ᶜ).toReal) =
        (fun n => 1 - (P (BoxLengthEvent L n)).toReal) from funext heq]
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (P (BoxLengthEvent L n)).toReal)
        atTop (nhds ((1 : ℝ) - 1)) := tendsto_const_nhds.sub hreal
    simpa using hsub
  let K : ℕ → Finset (ℤ × ℤ) := fun n => (finite_box n).toFinset
  let bad : ℕ → Set Ω := fun n => {w | π w ∉ BoxLengthEvent L n}
  have hbadmeas : ∀ n, MeasurableSet (bad n) := by
    intro n
    exact (measurableSet_boxLengthEvent L n).compl.preimage hE.measurePreserving_factor.measurable
  have hbadmeasure : ∀ n, Q (bad n) = P (BoxLengthEvent L n)ᶜ := by
    intro n
    change Q (π ⁻¹' (BoxLengthEvent L n)ᶜ) = P (BoxLengthEvent L n)ᶜ
    exact hE.measurePreserving_factor.measure_preimage
      ((measurableSet_boxLengthEvent L n).compl.nullMeasurableSet)
  have hbad : Tendsto (fun n : ℕ => (Q (bad n)).toReal) atTop (nhds 0) := by
    rw [show (fun n : ℕ => (Q (bad n)).toReal) =
        (fun n => (P (BoxLengthEvent L n)ᶜ).toReal) from
      funext (fun n => congrArg ENNReal.toReal (hbadmeasure n))]
    exact hbadP
  let count : ℕ → Ω → ℝ := fun n w => ∑ x ∈ K n, (A x).indicator (fun _ => (1 : ℝ)) w
  have hcountInt : ∀ n, Integrable (count n) Q := by
    intro n
    exact integrable_finsetSum (K n) (fun x _ => (integrable_const (1 : ℝ)).indicator (hImeas x))
  have hcountCard : ∀ n w, count n w =
      (((K n).filter fun x => x ∈ I w).card : ℝ) := by
    intro n w
    simp [count, A, Set.indicator, Finset.sum_boole]
  have hcountIntValue : ∀ n,
      (∫ w, count n w ∂Q) = (K n).card * (Q (A (0, 0))).toReal := by
    intro n
    change (∫ w, ∑ x ∈ K n, (A x).indicator (fun _ => (1 : ℝ)) w ∂Q) = _
    rw [integral_finsetSum (K n) (fun x _ =>
      (integrable_const (1 : ℝ)).indicator (hImeas x))]
    calc
      (∑ x ∈ K n, ∫ w, (A x).indicator (fun _ => (1 : ℝ)) w ∂Q) =
          ∑ x ∈ K n, (Q (A (0, 0))).toReal := by
        apply Finset.sum_congr rfl
        intro x hx
        have hfun : (fun w : Ω => (A x).indicator (fun _ => (1 : ℝ)) w) =
            (A x).indicator (1 : Ω → ℝ) := by funext w; rfl
        rw [show (∫ w, (A x).indicator (fun _ => (1 : ℝ)) w ∂Q) =
            ∫ w, (A x).indicator (1 : Ω → ℝ) w ∂Q from
          congrArg (fun f : Ω → ℝ => ∫ w, f w ∂Q) hfun]
        rw [integral_indicator_one (hImeas x), measureReal_def, hAstationary x]
      _ = (K n).card * (Q (A (0, 0))).toReal := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcountGood : ∀ᵐ w ∂Q, IsMetricConfig (π w) ∧
      (∀ y, y ∈ I w → ∃! x, x ∈ I w ∧ succ w x = y) ∧
      (∀ x, arrowPath (d w) x ∈ rays (π w) x) ∧
      (∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)) := by
    filter_upwards [hmetric, hpred, hgeo, hcoal] with w hwmetric hwpred hwgeo hwcoal
    exact ⟨hwmetric, hwpred, hwgeo, hwcoal⟩
  have hcountBound : ∀ n, ∀ᵐ w ∂Q,
      count n w ≤ (L * n + 1) + (K n).card * (bad n).indicator (fun _ => (1 : ℝ)) w := by
    intro n
    filter_upwards [hcountGood] with w ⟨hwmetric, hwpred, hwgeo, hwcoal⟩
    by_cases hgood : π w ∈ BoxLengthEvent L n
    · have hlen : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ (n : ℤ) →
        max |y.1| |y.2| ≤ (n : ℤ) → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic (π w) p →
          (p.length : ℝ) ≤ L * n := hgood
      have hbox : ∀ x ∈ (K n).filter (fun x => x ∈ I w),
          max |x.1| |x.2| ≤ (n : ℤ) := by
        intro x hx
        exact (finite_box n).mem_toFinset.mp ((Finset.mem_filter.mp hx).1)
      have hcomp : ∀ x ∈ (K n).filter (fun x => x ∈ I w),
          ∀ y ∈ (K n).filter (fun x => x ∈ I w),
            (∃ k, arrowPath (d w) x k = y) ∨ (∃ k, arrowPath (d w) y k = x) := by
        intro x hx y hy
        exact arrowPath_reaches_of_coalesce_of_unique_infinite_predecessor
          (fun y hy => by
            obtain ⟨z, hzI, hzy⟩ := hwpred y hy
            exact ⟨z, hzI, hzy⟩)
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (hwcoal x y)
      have hgeobox : ∀ x ∈ (K n).filter (fun x => x ∈ I w),
          arrowPath (d w) x ∈ rays (π w) x := by
        intro x hx
        exact hwgeo x
      have hcard := card_chain_box_le hwmetric hL
        ((K n).filter (fun x => x ∈ I w)) hbox hcomp hgeobox hlen
      rw [hcountCard]
      have hbadval : (bad n).indicator (fun _ => (1 : ℝ)) w = 0 := by
        simp [bad, hgood]
      rw [hbadval, mul_zero, add_zero]
      exact hcard
    · have hcountle : count n w ≤ (K n).card := by
        rw [hcountCard]
        exact_mod_cast Finset.card_filter_le (K n) (fun x => x ∈ I w)
      have hnonneg : 0 ≤ L * (n : ℝ) + 1 := by positivity
      simp [bad, hgood]
      linarith
  have hupperInt : ∀ n, Integrable
      (fun w => (L * n + 1) + (K n).card * (bad n).indicator (fun _ => (1 : ℝ)) w) Q := by
    intro n
    exact (integrable_const _).add
      (((integrable_const (1 : ℝ)).indicator (hbadmeas n)).const_mul (K n).card)
  have hupperIntValue : ∀ n,
      (∫ w, (L * n + 1) + (K n).card * (bad n).indicator (fun _ => (1 : ℝ)) w ∂Q) =
        L * n + 1 + (K n).card * (Q (bad n)).toReal := by
    intro n
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator
      (hbadmeas n)).const_mul (K n).card)]
    have hbadfun : (fun w : Ω => (bad n).indicator (fun _ => (1 : ℝ)) w) =
        (bad n).indicator (1 : Ω → ℝ) := by funext w; rfl
    rw [integral_const_mul,
      show (∫ w, (bad n).indicator (fun _ => (1 : ℝ)) w ∂Q) =
        ∫ w, (bad n).indicator (1 : Ω → ℝ) w ∂Q from
          congrArg (fun f : Ω → ℝ => ∫ w, f w ∂Q) hbadfun,
      integral_indicator_one (hbadmeas n), integral_const]
    simp [measureReal_def, hE.isProbabilityMeasure.measure_univ, smul_eq_mul]
  have hmeanBound : ∀ n,
      (K n).card * (Q (A (0, 0))).toReal ≤
        L * n + 1 + (K n).card * (Q (bad n)).toReal := by
    intro n
    have hmono := integral_mono_ae (hcountInt n) (hupperInt n)
      (hcountBound n)
    rw [hcountIntValue n, hupperIntValue n] at hmono
    exact hmono
  have hcardSq : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (K n).card := by
    intro n
    have h := box_card_lower_bound n
    have hnat : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
    have hcast : (n ^ 2 : ℕ) ≤ (K n).card := by
      simpa [K] using le_trans hnat h
    exact_mod_cast hcast
  have hrecip : Tendsto (fun n : ℕ => (L + 1) / (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hqzero : (Q (A (0, 0))).toReal = 0 := by
    by_contra hqne
    have hqnn : 0 ≤ (Q (A (0, 0))).toReal := ENNReal.toReal_nonneg
    have hqpos : 0 < (Q (A (0, 0))).toReal := lt_of_le_of_ne hqnn (Ne.symm hqne)
    have heps : ∀ᶠ n : ℕ in atTop,
        (L + 1) / (n : ℝ) < (Q (A (0, 0))).toReal / 2 :=
      hrecip.eventually (Iio_mem_nhds (by linarith))
    have hbadEps : ∀ᶠ n : ℕ in atTop,
        (Q (bad n)).toReal < (Q (A (0, 0))).toReal / 2 :=
      hbad.eventually (Iio_mem_nhds (by linarith))
    have hnpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
    obtain ⟨n, hn⟩ := (heps.and hbadEps |>.and hnpos).exists
    rcases hn with ⟨⟨hε, hbε⟩, hn⟩
    have hcardpos : 0 < (K n).card := by
      have : 0 < (n : ℝ) ^ 2 := by positivity
      exact_mod_cast (lt_of_lt_of_le this (hcardSq n))
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
    have hnum : 0 ≤ L * (n : ℝ) + 1 := by positivity
    have hdenSq : 0 < (n : ℝ) ^ 2 := by positivity
    have hratio : (L * n + 1) / (K n).card ≤ (L + 1) / n := by
      calc
        (L * n + 1) / (K n).card ≤ (L * n + 1) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hnum hdenSq (hcardSq n)
        _ ≤ ((L + 1) * n) / (n : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg (n : ℝ))
          nlinarith [hL, hn1]
        _ = (L + 1) / n := by field_simp [ne_of_gt hnR]
    have hmean := hmeanBound n
    have hqbound : (Q (A (0, 0))).toReal ≤
        (L * n + 1) / (K n).card + (Q (bad n)).toReal := by
      have hcardposR : (0 : ℝ) < ((K n).card : ℝ) := by exact_mod_cast hcardpos
      rw [← sub_le_iff_le_add, le_div_iff₀ hcardposR]
      nlinarith [hmean]
    linarith
  have hA0 : Q (A (0, 0)) = 0 := by
    have hfin : Q (A (0, 0)) ≠ ⊤ := measure_ne_top Q (A (0, 0))
    exact ((ENNReal.toReal_eq_zero_iff (Q (A (0, 0)))).mp hqzero).resolve_right hfin
  have hAx : ∀ x : ℤ × ℤ, Q (A x) = 0 := by
    intro x
    rw [hAstationary x, hA0]
  have hnotI : ∀ᵐ w ∂Q, ∀ x : ℤ × ℤ, x ∉ I w :=
    (ae_all_iff).2 (fun x => (measure_eq_zero_iff_ae_notMem).1 (hAx x))
  filter_upwards [hnotI] with w hw y
  have hnot : ¬ (ancestors (arrowPath (d w)) y).Infinite := by
    intro hy
    have : y ∈ I w := by
      simpa [I, succ, ancestors_arrowPath_eq_anc, AhlbergHoffman.R418.Back.infAnc] using hy
    exact hw y this
  by_contra hnf
  exact hnot hnf

/-- **Finite ancestor sets**: under A2, an environmental coalescing
family has, almost surely, finitely many ancestors at every vertex. -/
theorem ae_finite_ancestors (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G) :
    ∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, (ancestors (G ω) y).Finite := by
  classical
  let d : Config → ℤ × ℤ → ℤ × ℤ := fun ω x => G ω x 1 - x
  let hE := AhlbergHoffman.A2.isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hd : ∀ x, Measurable fun ω => d ω x := by
    intro x
    change Measurable (fun ω => G ω x 1 - x)
    have hcoord : Measurable fun ω => G ω x 1 := by
      exact (measurable_pi_iff.mp ((measurable_pi_iff.mp hG.1) x)) 1
    exact hcoord.sub measurable_const
  obtain ⟨_, hGray, hGcov, hGcoal⟩ := hG
  have hcov : ∀ᵐ ω ∂P, ∀ z x, d (R418.envAct z ω) x = d ω (x + z) := by
    filter_upwards [hGcov] with ω hω
    intro z x
    have hshift : G (R418.envAct z ω) x = fun k => G ω (x + z) k - z := by
      rw [R418.envAct, ← AhlbergHoffman.A2.latticeShift_eq_shift]
      exact hω x z
    change G (R418.envAct z ω) x 1 - x = G ω (x + z) 1 - (x + z)
    rw [hshift]
    abel_nf
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hpath : ∀ᵐ ω ∂P, arrowPath (d ω) = G ω := by
    filter_upwards [hmetric, hGray, hGcoal] with ω hω hRays hCoal
    obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hRays 0).2
    have hcompatible := (coalescing_family_busemann hω hRays hCoal hB).2.1
    have hpath : ∀ x, arrowPath (d ω) x = G ω x := by
      intro x
      funext k
      induction k with
      | zero => exact (hRays x).1.symm
      | succ k ih =>
          rw [arrowPath_succ, ih]
          change G ω x k + (G ω (G ω x k) 1 - G ω x k) = G ω x (k + 1)
          rw [hcompatible x k 1]
          abel_nf
    funext x
    exact hpath x
  have hgeo : ∀ᵐ ω ∂P, ∀ x, arrowPath (d ω) x ∈ rays ω x := by
    filter_upwards [hpath, hGray] with ω hp hRays x
    rw [congrFun hp x]
    exact hRays x
  have hcoal : ∀ᵐ ω ∂P, ∀ x y, Coalesce (arrowPath (d ω) x) (arrowPath (d ω) y) := by
    filter_upwards [hpath, hGcoal] with ω hp hCoal x y
    rw [congrFun hp x, congrFun hp y]
    exact hCoal x y
  have hfinite := ae_finite_ancestors_of_coalesce hP hE hd hcov hgeo hcoal
  filter_upwards [hfinite, hpath] with ω hfiniteω hpathω y
  simpa only [hpathω] using hfiniteω y

end AhlbergHoffman.A2.PartA
