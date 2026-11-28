/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Coordinates
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Finite rectangle counts and their stationary expectations -/

@[expose] public section

open MeasureTheory Filter Set Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.RowVelocity

theorem occupation_iterate {X : Type*} (σ : X → X) (L : X → Set (ℤ × ℤ)) (η : ℤ × ℤ)
    (hL : ∀ w x, x ∈ L (σ w) ↔ x + η ∈ L w) (n : ℕ) (w : X) (x : ℤ × ℤ) :
    x ∈ L (σ^[n] w) ↔ x + (n : ℤ) • η ∈ L w := by
  induction n generalizing x with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_smul, add_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', hL, ih]
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel_nf

theorem measure_occupation_translate {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {σ : X → X} (hσ : MeasurePreserving σ Q Q) {L : X → Set (ℤ × ℤ)} {η : ℤ × ℤ}
    (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    (hL : ∀ w x, x ∈ L (σ w) ↔ x + η ∈ L w) (n : ℕ) (x : ℤ × ℤ) :
    Q {w | x + (n : ℤ) • η ∈ L w} = Q {w | x ∈ L w} := by
  have he : {w | x + (n : ℤ) • η ∈ L w} = (σ^[n]) ⁻¹' {w | x ∈ L w} :=
    Set.ext fun w => (occupation_iterate σ L η hL n w x).symm
  rw [he]
  exact (hσ.iterate n).measure_preimage (hLm x).nullMeasurableSet

noncomputable def rectangle (ξ ζ : ℤ × ℤ) (F : Finset ℤ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (F ×ˢ Finset.range (N + 1)).image
    (fun p : ℤ × ℕ => p.1 • ζ + (p.2 : ℤ) • rotZ ξ)

theorem rectangle_injective {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1) :
    Function.Injective (fun p : ℤ × ℕ => p.1 • ζ + (p.2 : ℤ) • rotZ ξ) := by
  intro p q hpq
  have he := @basis_injective ξ ζ hζ (p.1, (p.2 : ℤ)) (q.1, (q.2 : ℤ)) hpq
  exact Prod.ext (congrArg (fun r : ℤ × ℤ => r.1) he)
    (Int.ofNat_inj.1 (congrArg (fun r : ℤ × ℤ => r.2) he))

noncomputable def occupationCount (D : Finset (ℤ × ℤ)) (L : Set (ℤ × ℤ)) : ℝ := by
  classical
  exact ∑ x ∈ D, if x ∈ L then 1 else 0

theorem occupationCount_eq_card (D : Finset (ℤ × ℤ)) (L : Set (ℤ × ℤ)) :
    occupationCount D L = ((D.filter (· ∈ L)).card : ℝ) := by
  classical
  simp only [occupationCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    apply_ite, Nat.cast_one, Nat.cast_zero]

theorem occupationCount_nonneg (D : Finset (ℤ × ℤ)) (L : Set (ℤ × ℤ)) :
    0 ≤ occupationCount D L := by
  rw [occupationCount_eq_card]
  exact Nat.cast_nonneg _

theorem occupationCount_le (D : Finset (ℤ × ℤ)) (L : Set (ℤ × ℤ)) :
    occupationCount D L ≤ D.card := by
  rw [occupationCount_eq_card]
  exact_mod_cast Finset.card_filter_le D (· ∈ L)

theorem measurable_occupationCount {X : Type*} [MeasurableSpace X]
    {L : X → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w}) (D : Finset (ℤ × ℤ)) :
    Measurable (fun w => occupationCount D (L w)) := by
  classical
  exact Finset.measurable_sum _ fun x _ => Measurable.ite (hLm x) measurable_const measurable_const

theorem integrable_occupationCount {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsFiniteMeasure Q] {L : X → Set (ℤ × ℤ)}
    (hLm : ∀ x, MeasurableSet {w | x ∈ L w}) (D : Finset (ℤ × ℤ)) :
    Integrable (fun w => occupationCount D (L w)) Q := by
  apply Integrable.of_bound (measurable_occupationCount hLm D).aestronglyMeasurable D.card
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (occupationCount_nonneg D (L w))]
    exact occupationCount_le D (L w)

theorem integral_occupationCount {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsFiniteMeasure Q] {L : X → Set (ℤ × ℤ)}
    (hLm : ∀ x, MeasurableSet {w | x ∈ L w}) (D : Finset (ℤ × ℤ)) :
    ∫ w, occupationCount D (L w) ∂Q = ∑ x ∈ D, (Q {w | x ∈ L w}).toReal := by
  classical
  unfold occupationCount
  change (∫ w, ∑ x ∈ D, ({w | x ∈ L w}.indicator fun _ => (1 : ℝ)) w ∂Q) = _
  rw [integral_finsetSum _ (fun x _ => (integrable_const (1 : ℝ)).indicator (hLm x))]
  apply Finset.sum_congr rfl
  intro x _
  change (∫ w, ({w | x ∈ L w}.indicator fun _ => (1 : ℝ)) w ∂Q) = _
  rw [integral_indicator (hLm x), setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem integral_rectangle_occupationCount {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q] {σ : X → X} (hσ : MeasurePreserving σ Q Q)
    {L : X → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w}) {ξ ζ : ℤ × ℤ}
    (hζ : dotZ ξ ζ = 1) (hL : ∀ w x, x ∈ L (σ w) ↔ x + rotZ ξ ∈ L w)
    (F : Finset ℤ) (N : ℕ) :
    ∫ w, occupationCount (rectangle ξ ζ F N) (L w) ∂Q =
      (N + 1 : ℝ) * ∑ a ∈ F, (Q {w | a • ζ ∈ L w}).toReal := by
  classical
  rw [integral_occupationCount hLm, rectangle, Finset.sum_image
    (fun _ _ _ _ h => rectangle_injective hζ h)]
  rw [Finset.sum_product F (Finset.range (N + 1))
    (fun x : ℤ × ℕ => (Q {w | x.1 • ζ + (x.2 : ℤ) • rotZ ξ ∈ L w}).toReal)]
  simp only [measure_occupation_translate hσ hLm hL, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]

theorem rectangle_card {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1) (F : Finset ℤ) (N : ℕ) :
    (rectangle ξ ζ F N).card = F.card * (N + 1) := by
  rw [rectangle, Finset.card_image_of_injective _ (rectangle_injective hζ),
    Finset.card_product, Finset.card_range]

theorem rectangle_mem_box {ξ ζ : ℤ × ℤ} {B N : ℕ}
    (hBζ : |ζ.1| ≤ B ∧ |ζ.2| ≤ B)
    (hBη : |(rotZ ξ).1| ≤ B ∧ |(rotZ ξ).2| ≤ B)
    {F : Finset ℤ} (hF : ∀ a ∈ F, |a| ≤ (N : ℤ))
    {x : ℤ × ℤ} (hx : x ∈ rectangle ξ ζ F N) :
    max |x.1| |x.2| ≤ ((2 * B * N : ℕ) : ℤ) := by
  obtain ⟨⟨a, j⟩, hp, rfl⟩ := Finset.mem_image.1 hx
  have ha := hF a (Finset.mem_product.1 hp).1
  have hj : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)
  have hjZ : (j : ℤ) ≤ N := by exact_mod_cast hj
  have hcoord (u v : ℤ) (hu : |u| ≤ B) (hv : |v| ≤ B) :
      |a * u + (j : ℤ) * v| ≤ 2 * (B : ℤ) * N := by
    have hh := abs_add_le (a * u) ((j : ℤ) * v)
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg j)] at hh
    have hu0 := abs_nonneg u
    have hv0 := abs_nonneg v
    have ha0 := abs_nonneg a
    nlinarith only [hh, hu0, hv0, ha0, ha, hjZ, hu, hv,
      Int.natCast_nonneg B, Int.natCast_nonneg N, Int.natCast_nonneg j]
  exact max_le (by simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] using hcoord ζ.1 (rotZ ξ).1 hBζ.1 hBη.1)
    (by simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat] using hcoord ζ.2 (rotZ ξ).2 hBζ.2 hBη.2)

/-- Expected occupation in a fixed-width rectangle has a uniformly bounded contribution
from the length event and a finite contribution from its complement. -/
theorem rectangle_expectation_le {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q] {π : X → Config} (hπ : Measurable π)
    {L : X → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    (hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w))
    (hsingle : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ,
      IsBigeodesic (π w) ℓ ∧ L w = range ℓ)
    {ξ ζ : ℤ × ℤ} {C : ℝ} (hC : 0 ≤ C) {B N : ℕ}
    (hBζ : |ζ.1| ≤ B ∧ |ζ.2| ≤ B)
    (hBη : |(rotZ ξ).1| ≤ B ∧ |(rotZ ξ).2| ≤ B)
    (F : Finset ℤ) (hF : ∀ a ∈ F, |a| ≤ (N : ℤ)) :
    ∫ w, occupationCount (rectangle ξ ζ F N) (L w) ∂Q ≤
      C * (2 * B * N : ℕ) + 1 + (rectangle ξ ζ F N).card *
        (Q {w | π w ∉ lengthEvent C (2 * B * N)}).toReal := by
  let D := rectangle ξ ζ F N
  let E := {w | π w ∉ lengthEvent C (2 * B * N)}
  have hEm : MeasurableSet E := (measurableSet_lengthEvent C _).compl.preimage hπ
  let g : X → ℝ := E.indicator (fun _ => (D.card : ℝ))
  have hg : Integrable g Q := (integrable_const _).indicator hEm
  have hgood : ∀ᵐ w ∂Q, occupationCount D (L w) ≤
      C * (2 * B * N : ℕ) + 1 + g w := by
    filter_upwards [hmetric, hsingle] with w hw hsingle
    by_cases he : w ∈ E
    · have hgval : g w = D.card := Set.indicator_of_mem he _
      rw [hgval]
      have hc0 : 0 ≤ C * (2 * B * N : ℕ) + 1 :=
        add_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) zero_le_one
      exact (occupationCount_le D (L w)).trans (le_add_of_nonneg_left hc0)
    · have hgval : g w = 0 := Set.indicator_of_notMem he _
      rw [hgval, add_zero]
      rcases hsingle with hempty | ⟨ℓ, hℓ, hr⟩
      · simp only [hempty, occupationCount, notMem_empty, ite_false, Finset.sum_const_zero]
        exact add_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) zero_le_one
      · rw [occupationCount_eq_card]
        apply card_le_lengthEvent hw hℓ hC (by simpa only [E, mem_ofPred_eq, not_not] using he)
        intro x hx
        obtain ⟨hxD, hxL⟩ := Finset.mem_filter.1 hx
        exact ⟨hr ▸ hxL, rectangle_mem_box hBζ hBη hF hxD⟩
  calc
    ∫ w, occupationCount D (L w) ∂Q ≤ ∫ w, (C * (2 * B * N : ℕ) + 1) + g w ∂Q :=
      integral_mono_ae (integrable_occupationCount hLm D) ((integrable_const _).add hg) hgood
    _ = _ := by
      rw [integral_add (integrable_const _) hg, integral_const, probReal_univ, one_smul,
        integral_indicator hEm, setIntegral_const, smul_eq_mul]
      exact congrArg (fun t : ℝ => C * (2 * B * N : ℕ) + 1 + t) (mul_comm _ _)

/-- The mean number of intersections with the integer transversal is finite.
The proof uses only positive iterates of the supplied, possibly noninvertible, shift. -/
theorem transversal_mass_ne_top {X : Type*} [MeasurableSpace X]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Q : Measure X} [IsProbabilityMeasure Q] {σ : X → X} (hσ : MeasurePreserving σ Q Q)
    {π : X → Config} (hπ : Measurable π) (hac : Q.map π ≪ P)
    {L : X → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    (hL : ∀ w x, x ∈ L (σ w) ↔ x + rotZ ξ ∈ L w)
    (hsingle : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ,
      IsBigeodesic (π w) ℓ ∧ L w = range ℓ) :
    ∑' a : ℤ, Q {w | a • ζ ∈ L w} ≠ ∞ := by
  obtain ⟨C, hC, hlength⟩ := exists_lengthEvent_compl_tendsto hP.linearGeodesicLength hac
  let B : ℕ := ζ.1.natAbs + ζ.2.natAbs + (rotZ ξ).1.natAbs + (rotZ ξ).2.natAbs + 1
  have hB : 0 < B := by dsimp only [B]; omega
  have hBζ : |ζ.1| ≤ (B : ℤ) ∧ |ζ.2| ≤ (B : ℤ) := by
    simp only [Int.abs_eq_natAbs]
    dsimp only [B]
    constructor <;> omega
  have hBη : |(rotZ ξ).1| ≤ (B : ℤ) ∧ |(rotZ ξ).2| ≤ (B : ℤ) := by
    simp only [Int.abs_eq_natAbs]
    dsimp only [B]
    constructor <;> omega
  have hscale : Tendsto (fun N : ℕ => 2 * B * N) atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun N hN => ?_⟩
    nlinarith only [hB, hN]
  have hbad : Tendsto (fun N : ℕ =>
      (Q {w | π w ∉ lengthEvent C (2 * B * N)}).toReal) atTop (𝓝 (0 : ℝ)) := by
    have he (N : ℕ) : Q {w | π w ∉ lengthEvent C (2 * B * N)} =
        Q.map π (lengthEvent C (2 * B * N))ᶜ := by
      rw [Measure.map_apply hπ (measurableSet_lengthEvent C _).compl]
      rfl
    simp_rw [he]
    exact (ENNReal.tendsto_toReal (by simp)).comp (hlength.comp hscale)
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    ae_of_ae_map hπ.aemeasurable (hac.ae_le (ae_isMetricConfig P hP))
  have hbound (F : Finset ℤ) :
      ∑ a ∈ F, (Q {w | a • ζ ∈ L w}).toReal ≤ C * (2 * B : ℕ) + 2 := by
    have hsmall : ∀ᶠ N in atTop,
        ((F.card : ℝ) + 1) * (Q {w | π w ∉ lengthEvent C (2 * B * N)}).toReal < 1 := by
      have hh := hbad.const_mul ((F.card : ℝ) + 1)
      rw [mul_zero] at hh
      exact hh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hlarge : ∀ᶠ N : ℕ in atTop, ∀ a ∈ F, |a| ≤ (N : ℤ) := by
      filter_upwards [eventually_ge_atTop (F.sup Int.natAbs)] with N hN a ha
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.le_sup (f := Int.natAbs) ha).trans hN
    obtain ⟨N, hsmallN, hlargeN⟩ := (hsmall.and hlarge).exists
    have hb0 : 0 ≤ (Q {w | π w ∉ lengthEvent C (2 * B * N)}).toReal := ENNReal.toReal_nonneg
    have hb1 : (F.card : ℝ) * (Q {w | π w ∉ lengthEvent C (2 * B * N)}).toReal ≤ 1 := by
      nlinarith only [hsmallN, hb0]
    have hi := rectangle_expectation_le hπ hLm hmetric hsingle hC hBζ hBη F hlargeN
    rw [integral_rectangle_occupationCount hσ hLm hζ hL, rectangle_card hζ] at hi
    push_cast at hi
    have hscaled := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ N + 1 by positivity)
    have hc0 : 0 ≤ C * (2 * B : ℕ) := mul_nonneg hC (Nat.cast_nonneg _)
    have hn0 : (0 : ℝ) < N + 1 := by positivity
    push_cast at hc0 ⊢
    nlinarith only [hi, hscaled, hc0, hn0]
  have hs : Summable (fun a : ℤ => (Q {w | a • ζ ∈ L w}).toReal) :=
    summable_of_sum_le (fun _ => ENNReal.toReal_nonneg) hbound
  have hh := hs.tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh

end AhlbergHoffman.A2.PartC.RowVelocity
