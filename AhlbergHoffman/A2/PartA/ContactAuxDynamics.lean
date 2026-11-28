/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.Ancestry
public import AhlbergHoffman.A2.PartA.Obligations.Stationarity
public import AhlbergHoffman.A2.PartA.CompareAux

/-!
# Rooting a stationary graph at its successor on the infinite-ancestry set

Marked mass transport proves preservation of the restricted finite measure, without ergodicity of
any translation. Covariance of the arrows is only required almost surely.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartA

/-- Translate the marks and the environment so that the first successor of zero becomes the root. -/
def contactSuccessor {Ω : Type*} (τ : ℤ × ℤ → Ω → Ω)
    (d : Ω → ℤ × ℤ → ℤ × ℤ) (w : Ω) : Ω := τ (d w 0) w

theorem measurable_contactSuccessor {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℤ × ℤ → Ω → Ω} (hτ : ∀ z, Measurable (τ z))
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : Measurable fun w => d w 0) :
    Measurable (contactSuccessor τ d) := by
  have hm : Measurable fun p : Ω × (ℤ × ℤ) => τ p.2 p.1 :=
    measurable_from_prod_countable_left hτ
  exact hm.comp (measurable_id.prodMk hd)

/-- The successor shift preserves the finite measure restricted to infinite ancestry at zero. -/
theorem measurePreserving_contactSuccessor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) :
    MeasurePreserving (contactSuccessor τ d)
      (Q.restrict {w | (ancestors (arrowPath (d w)) 0).Infinite})
      (Q.restrict {w | (ancestors (arrowPath (d w)) 0).Infinite}) := by
  classical
  let succ : Ω → ℤ × ℤ → ℤ × ℤ := fun w x => x + d w x
  let I : Ω → Set (ℤ × ℤ) := fun w => R418.Back.infAnc (succ w)
  let A : Set Ω := {w | (0 : ℤ × ℤ) ∈ I w}
  have hsm : ∀ x, Measurable fun w => succ w x :=
    fun x => measurable_const.add (hd x)
  have hA : MeasurableSet A := R418.Back.measurableSet_mem_infAnc hsm 0
  have hS := measurable_contactSuccessor hE.measurable_act (hd 0)
  have hscov : ∀ᵐ w ∂Q, ∀ z x, succ (τ z w) x = succ w (x + z) - z := by
    filter_upwards [hcov] with w hw z x
    dsimp [succ]
    rw [hw z x]
    abel
  have hpred : ∀ᵐ w ∂Q, ∀ y, y ∈ I w → ∃! x, x ∈ I w ∧ succ w x = y := by
    filter_upwards [ae_existsUnique_infinite_predecessor hE hd hcov hgeo] with w hw y hy
    have h := hw y (by simpa only [ancestors_arrowPath_eq_anc, I, succ,
      R418.Back.infAnc, Set.mem_ofPred_eq] using hy)
    simpa only [ancestors_arrowPath_eq_anc, I, succ, R418.Back.infAnc,
      Set.mem_ofPred_eq] using h
  have hpres : MeasurePreserving (contactSuccessor τ d) (Q.restrict A) (Q.restrict A) := by
    refine ⟨hS, Measure.ext fun s hs => ?_⟩
    let f : Ω → ℝ≥0∞ := s.indicator (fun _ => 1)
    let m : Ω → ℤ × ℤ → ℤ × ℤ → ℝ≥0∞ := fun w x y =>
      if x ∈ I w ∧ succ w x = y then f (τ y w) else 0
    have hm : ∀ x y, Measurable fun w => m w x y := by
      intro x y
      exact Measurable.ite
        ((R418.Back.measurableSet_mem_infAnc hsm x).inter
          (hsm x (measurableSet_singleton y)))
        ((measurable_const.indicator hs).comp (hE.measurable_act y)) measurable_const
    have hmcov : ∀ z x y, ∀ᵐ w ∂Q, m (τ z w) x y = m w (x + z) (y + z) := by
      intro z x y
      filter_upwards [hscov] with w hw
      have hshift := R418.Back.mem_infAnc_shift (fun u => hw z u) x
      simp only [m, I, hshift, hw z x, sub_eq_iff_eq_add, hE.act_add]
    have ht := MassTransport.lintegral_tsum_out_eq_in_ae hE.measurePreserving_act
      (fun x y => (hm x y).aemeasurable) hmcov
    have hout (w : Ω) : ∑' y, m w 0 y =
        A.indicator (fun w => f (contactSuccessor τ d w)) w := by
      by_cases hw : (0 : ℤ × ℤ) ∈ I w
      · simp [m, hw, A, Set.indicator, succ, contactSuccessor, eq_comm]
      · simp [m, hw, A, Set.indicator]
    have hin : ∀ᵐ w ∂Q, ∑' x, m w x 0 = A.indicator f w := by
      filter_upwards [hpred] with w hw
      by_cases h0 : (0 : ℤ × ℤ) ∈ I w
      · obtain ⟨x, hx, huniq⟩ := hw 0 h0
        rw [tsum_eq_single x]
        · simp [m, hx, A, h0, Set.indicator, hE.act_zero]
        · intro y hy
          have hnot : ¬ (y ∈ I w ∧ succ w y = 0) := by
            intro h
            exact hy (huniq y h)
          simp only [m, ite_eq_right hnot]
      · have hn (x : ℤ × ℤ) : ¬ (x ∈ I w ∧ succ w x = 0) := by
          rintro ⟨hx, hsucc⟩
          apply h0
          have h := R418.Back.succ_mem_infAnc hx
          rwa [hsucc] at h
        simp [m, hn, A, h0, Set.indicator]
    have heq : Q ((contactSuccessor τ d ⁻¹' s) ∩ A) = Q (s ∩ A) := by
      have ho : (fun w => A.indicator (fun w => f (contactSuccessor τ d w)) w) =
          ((contactSuccessor τ d ⁻¹' s) ∩ A).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext w
        by_cases hwa : w ∈ A <;> by_cases hws : contactSuccessor τ d w ∈ s <;>
          simp [Set.indicator, f, hwa, hws]
      have hi : A.indicator f = (s ∩ A).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext w
        by_cases hwa : w ∈ A <;> by_cases hws : w ∈ s <;>
          simp [Set.indicator, f, hwa, hws]
      calc
        Q ((contactSuccessor τ d ⁻¹' s) ∩ A) =
            ∫⁻ w, A.indicator (fun w => f (contactSuccessor τ d w)) w ∂Q := by
          rw [ho]
          simpa only [Pi.one_def] using
            (lintegral_indicator_one ((hS hs).inter hA) : _ = Q _).symm
        _ = ∫⁻ w, ∑' y, m w 0 y ∂Q := by simp only [hout]
        _ = ∫⁻ w, ∑' x, m w x 0 ∂Q := ht
        _ = ∫⁻ w, A.indicator f w ∂Q := lintegral_congr_ae hin
        _ = Q (s ∩ A) := by
          rw [hi]
          simpa only [Pi.one_def] using
            (lintegral_indicator_one (hs.inter hA) : _ = Q _)
    rw [Measure.map_apply hS hs, Measure.restrict_apply (hS hs),
      Measure.restrict_apply hs]
    exact heq
  simpa only [A, I, succ, R418.Back.infAnc, Set.mem_ofPred_eq,
    ancestors_arrowPath_eq_anc] using hpres

/-- The zero-average criterion also applies to a finite invariant measure, including
the zero measure. Normalization introduces no ergodicity hypothesis. -/
theorem ae_eq_zero_of_tendsto_average_finite {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {S : Ω → Ω}
    (hS : MeasurePreserving S Q Q) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ w, 0 ≤ f w)
    (havg : ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, f (S^[j] w)) atTop (𝓝 0)) :
    ∀ᵐ w ∂Q, f w = 0 := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · have : NeZero Q := ⟨hQ⟩
    have h := ae_eq_zero_of_tendsto_average (hS.smul_measure ((Q univ)⁻¹)) hf hf0
      (Measure.ae_smul_measure havg _)
    exact (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))).mp h

/-- Successive root shifts follow the arrow path, even when covariance holds only on the given
sample. -/
theorem iterate_contactSuccessor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {d : Ω → ℤ × ℤ → ℤ × ℤ} {w : Ω}
    (hcov : ∀ z x, d (τ z w) x = d w (x + z)) (n : ℕ) :
    (contactSuccessor τ d)^[n] w = τ (arrowPath (d w) 0 n) w := by
  induction n with
  | zero => exact (hE.act_zero w).symm
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [contactSuccessor]
      rw [hcov, zero_add, ← hE.act_add, add_comm (d w _), arrowPath_succ]

end AhlbergHoffman.A2.PartA
