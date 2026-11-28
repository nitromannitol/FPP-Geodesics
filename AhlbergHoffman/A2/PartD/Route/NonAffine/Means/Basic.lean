/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Means along the empirical mixtures: measure-theoretic preliminaries

Measurability of the points `empPoint`, the slice formula for `P ⊗ Unif(K_N)`, the stationarity identity for
passage-time tails, and the integral formulas for `empMixture` (used by the convergence of the edge means and by
the telescoping statement).
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

section Measurability

variable {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

theorem measurable_empPoint_slice (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (u : ℤ × ℤ) :
    Measurable fun ω => empPoint H B ω u := by
  refine Measurable.prodMk (A2.measurable_latticeShift u) (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hBm _ _
  · refine measurable_pi_iff.2 fun x => ?_
    exact (measurable_of_countable (fun z : ℤ × ℤ => z - (u + x))).comp (hHm _ _)

theorem measurable_empPoint_shift (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (k : ℤ × ℤ) :
    Measurable fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k) :=
  measurable_from_prod_countable_left fun U => measurable_empPoint_slice hHm hBm (U + k)

end Measurability

section Slices

variable (P : Measure Config) [IsProbabilityMeasure P]

/-- Slice formula for `P ⊗ Unif(K_N)`. -/
theorem lintegral_prod_uniformBox (N : ℕ) {F : Config × (ℤ × ℤ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(P.prod (uniformBox N)) =
      ((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ U ∈ boxFinset N, ∫⁻ ω, F (ω, U) ∂P := by
  rw [lintegral_prod_symm _ hF.aemeasurable]
  unfold uniformBox
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]

theorem lintegral_fst_uniformBox (N : ℕ) {G : Config → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p.1 ∂(P.prod (uniformBox N)) = ∫⁻ ω, G ω ∂P := by
  rw [lintegral_prod_uniformBox P N (F := fun p => G p.1) (hG.comp measurable_fst)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]

omit [IsProbabilityMeasure P] in
theorem ae_snd_mem_boxFinset (N : ℕ) :
    ∀ᵐ p ∂(P.prod (uniformBox N)), p.2 ∈ boxFinset N := by
  have h : ∀ᵐ y ∂(uniformBox N), y ∈ boxFinset N := by
    rw [ae_iff]
    have := uniformBox_apply_compl N
    convert this using 2
  exact Measure.quasiMeasurePreserving_snd.ae h

omit [IsProbabilityMeasure P] in
theorem ae_fst_of_ae {φ : Config → Prop} (h : ∀ᵐ ω ∂P, φ ω) (N : ℕ) :
    ∀ᵐ p ∂(P.prod (uniformBox N)), φ p.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- Stationarity of passage-time functionals along `P ⊗ Unif(K_N)`. -/
theorem lintegral_passageTime_shift
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P) (N : ℕ) (ψ : ℝ → ℝ≥0∞)
    (hψ : Measurable ψ) (k e : ℤ × ℤ) :
    ∫⁻ p, ψ (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) ∂(P.prod (uniformBox N)) =
      ∫⁻ ω, ψ (passageTime ω 0 e : ℝ) ∂P := by
  have hmeas : ∀ x y : ℤ × ℤ, Measurable fun ω => ψ (passageTime ω x y : ℝ) := fun x y =>
    hψ.comp (Shape.measurable_passageTime_real x y)
  have hF : Measurable fun p : Config × (ℤ × ℤ) => ψ (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) :=
    measurable_from_prod_countable_left fun U => hmeas (U + k) (U + k + e)
  rw [lintegral_prod_uniformBox P N hF]
  have hU : ∀ U : ℤ × ℤ, ∫⁻ ω, ψ (passageTime ω (U + k) (U + k + e) : ℝ) ∂P =
      ∫⁻ ω, ψ (passageTime ω 0 e : ℝ) ∂P := by
    intro U
    have h1 := (hmp (U + k)).lintegral_comp (hmeas 0 e)
    rw [← h1]
    refine lintegral_congr fun ω => ?_
    rw [A2.passageTime_latticeShift, zero_add, add_comm e]
  simp only [hU, Finset.sum_const, nsmul_eq_mul]
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]

end Slices

end AhlbergHoffman.A2.PartD
