/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterBound
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupLaw
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupShift
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurable
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterWeights
public import AhlbergHoffman.A2.Faces.Obligations.Area.SmallTimesTight
public import AhlbergHoffman.A2.Faces.Obligations.Area.ZeroAreaAux
public import AhlbergHoffman.A2.Faces.Obligations.Area.ZeroAreaAuxProb

/-!
# Comparison with a walk on one column
Part II, Section 5.2 (subsec:expected, eq:strip ⇒ every triple has area zero).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Comparison with a walk on one column** (Part II, Section 5.2). For a measurably enumerated
covariant collection of represented ends satisfying `eq:strip` along signed axes `a, Rot a` and `v = a + β Rot a`,
`|β| ≤ 1`, almost surely the face supremum `H_F` vanishes on every unit face. -/
theorem faceSup_eq_zero_of_strip (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (hβ : |β| ≤ 1)
    (hstrip : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (⨆ x ∈ squarePerimeter a N,
      busemannRange (fun i => B i ω) (columnProj a β x) x) / (N : ENNReal)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ, faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c) = 0 := by
  classical
  obtain ⟨C, hC⟩ := (perimeter_passageTimes P hP).1
  have hT := (perimeter_passageTimes P hP).2
  have hmeas : ∀ W : List (ℤ × ℤ), Measurable fun ω =>
      min (faceSup ω (fun i => H i ω) (fun i => B i ω) W) 1 := fun W =>
    (measurable_faceSup H B hHB.1 hHB.2.1 W).min measurable_const
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → Config → ENNReal, ∀ n ω, Y n ω =
      4 * zeroAreaAuxMax a β B ω (n + 1) / ((n + 1 : ℕ) : ENNReal) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Config → ENNReal, ∀ n ω, Z n ω =
      zeroAreaAuxSum a β ω (n + 1) / ((n + 1 : ℕ) : ENNReal) := ⟨_, fun _ _ => rfl⟩
  have hNinv : ∀ n : ℕ, ((n + 1 : ℕ) : ENNReal) * ((n + 1 : ℕ) : ENNReal)⁻¹ = 1 := fun n =>
    ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _)
  have hYm : ∀ n, Measurable (Y n) := fun n => by
    have h := ((zeroAreaAux_measurable_max a β B hHB.2.1 (n + 1)).const_mul 4).mul_const
      (((n + 1 : ℕ) : ENNReal)⁻¹)
    have e : Y n = fun ω => 4 * zeroAreaAuxMax a β B ω (n + 1) * ((n + 1 : ℕ) : ENNReal)⁻¹ := by
      funext ω; rw [hYdef, div_eq_mul_inv]
    rw [e]; exact h
  have hZm : ∀ n, Measurable (Z n) := fun n => by
    have h := (zeroAreaAux_measurable_sum a β (n + 1)).mul_const (((n + 1 : ℕ) : ENNReal)⁻¹)
    have e : Z n = fun ω => zeroAreaAuxSum a β ω (n + 1) * ((n + 1 : ℕ) : ENNReal)⁻¹ := by
      funext ω; rw [hZdef, div_eq_mul_inv]
    rw [e]; exact h
  -- the small factor tends to zero almost surely
  have hY0 : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
    filter_upwards [hstrip, hT] with ω h1 h2
    simp only [hYdef]
    exact zeroAreaAux_tendsto_max ha hβ B h1 h2
  -- the tight factor has bounded mean
  have hZC : ∀ n, ∫⁻ ω, Z n ω ∂P ≤ 8 * ENNReal.ofReal C := by
    intro n
    have hN : 0 < n + 1 := Nat.succ_pos n
    have hbd := zeroAreaAux_lintegral_sum_le hC ha hβ hN (P := P)
    have e : (fun ω => Z n ω) = fun ω => zeroAreaAuxSum a β ω (n + 1) *
        ((n + 1 : ℕ) : ENNReal)⁻¹ := by
      funext ω; rw [hZdef, div_eq_mul_inv]
    rw [e, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.succ_ne_zero n))]
    calc (∫⁻ ω, zeroAreaAuxSum a β ω (n + 1) ∂P) * ((n + 1 : ℕ) : ENNReal)⁻¹
        ≤ ((4 * (n + 1) : ℕ) * (2 * ENNReal.ofReal C)) * ((n + 1 : ℕ) : ENNReal)⁻¹ :=
          mul_le_mul' hbd le_rfl
      _ = 8 * ENNReal.ofReal C * (((n + 1 : ℕ) : ENNReal) * ((n + 1 : ℕ) : ENNReal)⁻¹) := by
          push_cast; ring
      _ = 8 * ENNReal.ofReal C := by rw [hNinv, mul_one]
  have hlim := tendsto_lintegral_min_one_of_ae_tendsto_zero P Y Z
    (fun n => (hYm n).aemeasurable) (fun n => (hZm n).aemeasurable) hY0
    (8 * ENNReal.ofReal C) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hZC
  -- the mean of the truncated face supremum is bounded by the product
  have hle : ∀ n, ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P ≤
      ∫⁻ ω, min 1 (Y n ω * Z n ω) ∂P := by
    intro n
    have hN : 0 < n + 1 := Nat.succ_pos n
    have hlaw := lintegral_sum_min_faceSup_axisFace P hP H B hHB a ha (n + 1)
    have hN2 : (((n + 1 : ℕ) : ENNReal)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
    have hN2t : (((n + 1 : ℕ) : ENNReal)) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hpt : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        min (faceSup ω (fun i => H i ω) (fun i => B i ω)
          (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) 1 ≤
        (((n + 1 : ℕ) : ENNReal)) ^ 2 * min 1 (Y n ω * Z n ω) := by
      filter_upwards [ae_isMetricConfig P hP, hHB.2.2.1] with ω hω hrep
      have hbound : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          faceSup ω (fun i => H i ω) (fun i => B i ω)
            (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
          4 * zeroAreaAuxMax a β B ω (n + 1) * zeroAreaAuxSum a β ω (n + 1) :=
        sum_faceSup_le_perimeter ω hω (fun i => H i ω) (fun i => B i ω)
          (fun i => (hrep i).1) (fun i => (hrep i).2) a ha β hβ (n + 1)
      have h1 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          min (faceSup ω (fun i => H i ω) (fun i => B i ω)
            (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) 1 ≤
          4 * zeroAreaAuxMax a β B ω (n + 1) * zeroAreaAuxSum a β ω (n + 1) :=
        le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => min_le_left _ _) hbound
      have h2 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          min (faceSup ω (fun i => H i ω) (fun i => B i ω)
            (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) 1 ≤
          (((n + 1 : ℕ) : ENNReal)) ^ 2 := by
        calc _ ≤ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), (1 : ENNReal) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => min_le_right _ _
          _ = (((n + 1 : ℕ) : ENNReal)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
      have h3 : (((n + 1 : ℕ) : ENNReal)) ^ 2 * (Y n ω * Z n ω) =
          4 * zeroAreaAuxMax a β B ω (n + 1) * zeroAreaAuxSum a β ω (n + 1) := by
        rw [hYdef, hZdef]
        calc (((n + 1 : ℕ) : ENNReal)) ^ 2 *
              (4 * zeroAreaAuxMax a β B ω (n + 1) / ((n + 1 : ℕ) : ENNReal) *
                (zeroAreaAuxSum a β ω (n + 1) / ((n + 1 : ℕ) : ENNReal)))
            = 4 * zeroAreaAuxMax a β B ω (n + 1) * zeroAreaAuxSum a β ω (n + 1) *
                (((n + 1 : ℕ) : ENNReal) * ((n + 1 : ℕ) : ENNReal)⁻¹) ^ 2 := by
              simp only [div_eq_mul_inv]; ring
          _ = _ := by rw [hNinv, one_pow, mul_one]
      rw [mul_min_of_nonneg _ _ zero_le, mul_one, h3]
      exact le_min h2 h1
    have h4 : (((n + 1 : ℕ) : ENNReal)) ^ 2 *
        ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P ≤
        (((n + 1 : ℕ) : ENNReal)) ^ 2 * ∫⁻ ω, min 1 (Y n ω * Z n ω) ∂P := by
      calc (((n + 1 : ℕ) : ENNReal)) ^ 2 *
            ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P
          = ∫⁻ ω, ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              min (faceSup ω (fun i => H i ω) (fun i => B i ω)
                (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) 1 ∂P := hlaw.symm
        _ ≤ ∫⁻ ω, (((n + 1 : ℕ) : ENNReal)) ^ 2 * min 1 (Y n ω * Z n ω) ∂P :=
            lintegral_mono_ae hpt
        _ = _ := lintegral_const_mul' _ _ hN2t
    exact (ENNReal.mul_le_mul_iff_right hN2 hN2t).mp h4
  have hm0 : ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hz : ∀ᵐ ω ∂P, faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0) = 0 := by
    have h := (lintegral_eq_zero_iff (hmeas (unitFace 0))).mp hm0
    filter_upwards [h] with ω hω
    simpa using hω
  refine ae_all_iff.mpr fun c => ?_
  have h1 := faceSup_latticeShift P hP H B hHB c 0
  have h2 := (hP.ergodic.1 c).quasiMeasurePreserving.ae
    (p := fun ω' : Config => faceSup ω' (fun i => H i ω') (fun i => B i ω') (unitFace 0) = 0) hz
  filter_upwards [h1, h2] with ω e1 e2
  rw [zero_add] at e1
  rw [← e1]
  exact e2

end AhlbergHoffman.A2.Faces
