/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration

/-!
# A small factor times a tight factor
Part II, Section 5.2 and (5.8) (the product of a factor tending to zero and a factor with bounded expectation tends to zero in probability).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A small factor times a tight factor** (Part II, Section 5.2). On a probability space, if
`Y n → 0` almost surely and the integrals of `Z n` are bounded, then `∫ min 1 (Y n Z n) → 0`. -/
theorem tendsto_lintegral_min_one_of_ae_tendsto_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (Y Z : ℕ → α → ENNReal)
    (hY : ∀ n, AEMeasurable (Y n) μ) (hZ : ∀ n, AEMeasurable (Z n) μ)
    (hY0 : ∀ᵐ a ∂μ, Tendsto (fun n => Y n a) atTop (𝓝 0))
    (C : ENNReal) (hC : C ≠ ⊤) (hZC : ∀ n, ∫⁻ a, Z n a ∂μ ≤ C) :
    Tendsto (fun n => ∫⁻ a, min 1 (Y n a * Z n a) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- choose a finite truncation level `M` with `C / M < ε / 2`
  have hCM : Tendsto (fun m : ℕ => C * ((m : ENNReal))⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
  obtain ⟨m, hm1, hmC⟩ := (((eventually_ge_atTop 1).and
    (hCM.eventually (gt_mem_nhds hε2)))).exists
  have hM0 : ((m : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm1)
  have hMt : ((m : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  set M : ENNReal := ((m : ℕ) : ENNReal) with hMdef
  -- the first term tends to zero by dominated convergence
  have h1 : Tendsto (fun n => ∫⁻ a, min 1 (Y n a * M) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n a => min 1 (Y n a * M)) (f := fun _ => 0) (fun _ => 1)
      (fun n => (aemeasurable_const.min ((hY n).mul_const M)))
      (fun n => Filter.Eventually.of_forall fun a => min_le_left _ _)
      (by simp)
      (hY0.mono fun a ha => by
        have h := ENNReal.Tendsto.mul_const ha (Or.inr hMt)
        simpa using (tendsto_const_nhds (x := (1 : ENNReal))).min h)
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp h1) (ε / 2) hε2] with n hn
  -- pointwise bound by the truncated term plus `Z / M`
  have hpt : ∀ a, min 1 (Y n a * Z n a) ≤ min 1 (Y n a * M) + M⁻¹ * Z n a := by
    intro a
    rcases le_total (Z n a) M with h | h
    · exact le_trans (min_le_min le_rfl (mul_le_mul' le_rfl h)) le_self_add
    · refine le_trans (min_le_left _ _) (le_trans ?_ le_add_self)
      calc (1 : ENNReal) = M⁻¹ * M := (ENNReal.inv_mul_cancel hM0 hMt).symm
        _ ≤ M⁻¹ * Z n a := mul_le_mul' le_rfl h
  calc ∫⁻ a, min 1 (Y n a * Z n a) ∂μ
      ≤ ∫⁻ a, (min 1 (Y n a * M) + M⁻¹ * Z n a) ∂μ := lintegral_mono hpt
    _ = ∫⁻ a, min 1 (Y n a * M) ∂μ + M⁻¹ * ∫⁻ a, Z n a ∂μ := by
        rw [lintegral_add_left' (aemeasurable_const.min ((hY n).mul_const M)),
          lintegral_const_mul'' _ (hZ n)]
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add hn ?_
        exact le_trans (mul_le_mul' le_rfl (hZC n)) (by rw [mul_comm]; exact hmC.le)
    _ = ε := ENNReal.add_halves ε

end AhlbergHoffman.A2.Faces
