/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Obligations.Area.SmallTimesTight

/-!
# A measurable covariant quantity dominated by a vanishing-times-tight product is zero
Part II, Section 5.2 (divide by N², bounded left side with mean E(H_F ∧ 1), product tends to zero in probability).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **A measurable covariant quantity dominated by a vanishing-times-tight product is zero** (Part II, Section 5.2). Let `S ω c ∈ [0, ∞]` be measurable in `ω` with
`S (θ_z ω) c = S ω (c + z)`. If for every `N` the sum of `S ω (j, k)` over `0 ≤ j, k < N` is at most `N² X_N Y_N`, where
`X_N → 0` almost surely and `∫ Y_N` is bounded, then `S ω c = 0` almost surely, for every `c`. -/
theorem ae_eq_zero_of_perimeter_product (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (S : Config → ℤ × ℤ → ENNReal) (hSm : ∀ c, Measurable fun ω => S ω c)
    (hScov : ∀ z c : ℤ × ℤ, ∀ᵐ ω ∂P, S (latticeShift z ω) c = S ω (c + z))
    (X Y : ℕ → Config → ENNReal) (hXm : ∀ N, AEMeasurable (X N) P) (hYm : ∀ N, AEMeasurable (Y N) P)
    (hbound : ∀ᵐ ω ∂P, ∀ N : ℕ, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, S ω ((j : ℤ), (k : ℤ)) ≤
      (N : ENNReal) ^ 2 * (X N ω * Y N ω))
    (hX : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => X N ω) atTop (𝓝 0))
    (hY : ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ N : ℕ, ∫⁻ ω, Y N ω ∂P ≤ M) :
    ∀ c : ℤ × ℤ, ∀ᵐ ω ∂P, S ω c = 0 := by
  classical
  obtain ⟨M, hM, hYM⟩ := hY
  have hmeas : ∀ c : ℤ × ℤ, Measurable fun ω => min 1 (S ω c) := fun c =>
    measurable_const.min (hSm c)
  -- the expectation of `min 1 (S · c)` is the same at every `c`, by stationarity
  have hlaw : ∀ c : ℤ × ℤ, ∫⁻ ω, min 1 (S ω c) ∂P = ∫⁻ ω, min 1 (S ω 0) ∂P := by
    intro c
    calc ∫⁻ ω, min 1 (S ω c) ∂P
        = ∫⁻ ω, min 1 (S (latticeShift c ω) 0) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hScov c 0] with ω hω
          rw [hω, zero_add]
      _ = ∫⁻ ω, min 1 (S ω 0) ∂P := (hP.ergodic.1 c).lintegral_comp (hmeas 0)
  set s : ENNReal := ∫⁻ ω, min 1 (S ω 0) ∂P with hs
  have hsum : ∀ N : ℕ, ∫⁻ ω, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      min 1 (S ω ((j : ℤ), (k : ℤ))) ∂P = (N : ENNReal) ^ 2 * s := by
    intro N
    rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ fun k _ => hmeas _)]
    have hterm : ∀ j ∈ Finset.range N, ∫⁻ ω, ∑ k ∈ Finset.range N,
        min 1 (S ω ((j : ℤ), (k : ℤ))) ∂P = (N : ENNReal) * s := by
      intro j _
      rw [lintegral_finsetSum _ (fun k _ => hmeas _)]
      rw [Finset.sum_congr rfl (fun k _ => hlaw _)]
      simp
    rw [Finset.sum_congr rfl hterm]
    simp [pow_two, mul_assoc]
  -- pathwise, the average of `min 1 S` over the square is at most `min 1 (X_N Y_N)`
  have hle : ∀ N : ℕ, (N : ENNReal) ^ 2 * s ≤
      (N : ENNReal) ^ 2 * ∫⁻ ω, min 1 (X N ω * Y N ω) ∂P := by
    intro N
    rw [← hsum N, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [hbound] with ω hω
    rcases min_cases 1 (X N ω * Y N ω) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, min 1 (S ω ((j : ℤ), (k : ℤ)))
          ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (1 : ENNReal) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => min_le_left _ _
        _ = (N : ENNReal) ^ 2 * 1 := by simp [pow_two]
    · rw [h]
      exact le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => min_le_right _ _)
        (hω N)
  have hlim := AhlbergHoffman.A2.Faces.tendsto_lintegral_min_one_of_ae_tendsto_zero P X Y hXm hYm
    hX M hM hYM
  have hs0 : s = 0 := by
    refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h0 : (N : ENNReal) ^ 2 ≠ 0 := by
      have : (N : ENNReal) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
      simpa using this
    exact (ENNReal.mul_le_mul_iff_right h0 (by simp)).1 (hle N)
  intro c
  have h0 : ∫⁻ ω, min 1 (S ω c) ∂P = 0 := (hlaw c).trans hs0
  have h1 := (lintegral_eq_zero_iff (hmeas c)).1 h0
  filter_upwards [h1] with ω hω
  by_contra hne
  have hpos : 0 < min 1 (S ω c) := lt_min one_pos (pos_iff_ne_zero.2 hne)
  exact hpos.ne' hω

end AhlbergHoffman.A2.EndBoundary
