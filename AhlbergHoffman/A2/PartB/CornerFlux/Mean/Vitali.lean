/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence of means from a bounded `L^q` norm

A sequence bounded in `L^q` (`1 < q < ∞`) on a probability space is uniformly integrable, so almost
sure convergence to a constant gives convergence of the means (Vitali).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux.Mean

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

theorem unifIntegrable_of_bdd_Lp [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {q : ℝ≥0∞}
    (hq : 1 < q) (hqt : q ≠ ⊤) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hb : ∀ n, eLpNorm (f n) q P ≤ A) :
    UnifIntegrable f 1 P := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqr : 1 < q.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt).2 hq
    simpa using this
  set θ : ℝ := 1 - 1 / q.toReal with hθ
  have hθpos : 0 < θ := by
    rw [hθ]
    have : 1 / q.toReal < 1 := by rw [div_lt_one (by linarith)]; exact hqr
    linarith
  rw [unifIntegrable_iff]
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ≥0∞ => A * δ ^ θ) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ≥0∞ => δ ^ θ) (𝓝 0) (𝓝 (0 ^ θ)) :=
      (ENNReal.continuous_rpow_const (y := θ)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hθpos] at h1
    have := ENNReal.Tendsto.const_mul h1 (Or.inr hA)
    simpa using this
  have hev := hlim.eventually (gt_mem_nhds hε)
  rw [ENNReal.nhds_zero_basis_Iic.eventually_iff] at hev
  obtain ⟨δ, hδ, hδ'⟩ := hev
  refine ⟨δ, hδ, fun n s hs => ?_⟩
  have hres : eLpNorm (f n) 1 (P.restrict s) ≤
      eLpNorm (f n) q (P.restrict s) * (P.restrict s) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq.le ((hf n).restrict)
  have h2 : eLpNorm (f n) q (P.restrict s) ≤ A :=
    (eLpNorm_restrict_le _ _ _ _).trans (hb n)
  have h3 : (P.restrict s) Set.univ ≤ δ := by
    rw [Measure.restrict_apply_univ]; exact hs
  have h4 : (P.restrict s) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≤ δ ^ θ := by
    have : (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) = θ := by simp [hθ]
    rw [this]; exact ENNReal.rpow_le_rpow h3 hθpos.le
  exact (hres.trans (mul_le_mul' h2 h4)).trans (hδ' (Set.mem_Iic.2 le_rfl)).le

theorem tendsto_integral_of_bdd_Lp [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {q : ℝ≥0∞}
    (hq : 1 < q) (hqt : q ≠ ⊤) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hb : ∀ n, eLpNorm (f n) q P ≤ A) (c : ℝ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 c) := by
  have hui := unifIntegrable_of_bdd_Lp hq hqt A hA hf hb
  have hg : MemLp (fun _ : Ω => c) 1 P := memLp_const c
  have hT := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf hg hui hlim
  have hint : ∀ n, Integrable (f n) P := fun n =>
    ⟨hf n, by
      have h1 : eLpNorm (f n) 1 P ≤ eLpNorm (f n) q P * P Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq.le (hf n)
      rw [hasFiniteIntegral_iff_enorm, ← eLpNorm_one_eq_lintegral_enorm (hf n)]
      refine h1.trans_lt ?_
      rw [measure_univ, ENNReal.one_rpow, mul_one]
      exact (hb n).trans_lt hA.lt_top⟩
  have := tendsto_integral_of_L1 (fun _ : Ω => c) aestronglyMeasurable_const
    (Filter.Eventually.of_forall hint) (by
      refine hT.congr fun n => ?_
      rw [eLpNorm_one_eq_lintegral_enorm ((hf n).sub aestronglyMeasurable_const)]
      rfl)
  simpa using this

end AhlbergHoffman.A2.PartB.CornerFlux.Mean
