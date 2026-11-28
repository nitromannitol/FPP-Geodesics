/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
import AhlbergHoffman.Ordinary.Obligations.Differentiability.LocalShapeMeanAux

/-!
# Local mean shape estimate

Source: Part I, Section 3 (E|T(A,p) - mu(p - A)| = o(s), uniformly over the endpoints; (R) for bounded l and Cauchy-Schwarz for the tail).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Local mean shape estimate** (Part I, Section 3). Under the broader law, for fixed `D, K, η > 0` and all large `s`, for
every root `A` and every column segment `{(c, y) : y₁ ≤ y ≤ y₂}` at horizontal distance at most `D s` from `A` and
within a box of size `K s`, the mean of the largest error `|T(A, (c, y)) - μ((c, y) - A)|` is at most `η s`. -/
theorem exists_forall_lintegral_iSup_abs_passageTime_sub_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D K η : ℝ) (hD : 0 < D) (hK : 0 < K)
    (hη : 0 < η) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∀ (A : ℤ × ℤ) (c y₁ y₂ : ℤ),
      |((c - A.1 : ℤ) : ℝ)| ≤ D * s → |((y₁ - A.2 : ℤ) : ℝ)| ≤ K * s → ((y₂ - y₁ : ℤ) : ℝ) ≤ K * s →
      ∫⁻ ω, ⨆ y ∈ Finset.Icc y₁ y₂,
        ENNReal.ofReal |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))| ∂P ≤
          ENNReal.ofReal (η * s) := by
  classical
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  obtain ⟨β, hβ, hμβ⟩ := Convex.exists_le_mul_norm μ.1
  let R := D + 2 * K
  have hR : 0 < R := by dsimp [R]; positivity
  let I := ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P
  have hI : I ≠ ∞ := hP.lintegral_sq_min_lt_top.ne
  let M := (9 ^ 6 : ℝ) * I.toReal * R ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let b := β * R
  have hb : 0 ≤ b := mul_nonneg hβ hR.le
  obtain ⟨L, δ, hL, hδ, hparameters⟩ :=
    LocalShapeMeanAux.exists_truncation_parameters M b η hM hb hη
  obtain ⟨s₀, hprob⟩ := eventually_measure_exists_abs_passageTime_sub_gt_le
    P hiid hμ R (η / 3) hR (by positivity) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨max s₀ 1, fun s hs A c y₁ y₂ hc hy₁ hy₂ ↦ ?_⟩
  have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hs
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hs)
  let E : Set Config := {ω | ∃ w : ℤ × ℤ, ‖toPlane (w - A)‖ ≤ R * s ∧
    (η / 3) * s < |(passageTime ω A w : ℝ) - μ.1 (toPlane (w - A))|}
  have hE : MeasurableSet E := by
    dsimp only [E]
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro w
    have hm : Measurable (fun ω ↦ |(passageTime ω A w : ℝ) - μ.1 (toPlane (w - A))|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((Shape.measurable_passageTime_real A w).sub
          (measurable_const (a := μ.1 (toPlane (w - A))))).norm
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_lt measurable_const hm)
  let f : Config → ℝ≥0∞ := fun ω ↦ ⨆ y ∈ Finset.Icc y₁ y₂,
    ENNReal.ofReal |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))|
  let t : Config → ℝ≥0∞ := fun ω ↦ ⨆ y ∈ Finset.Icc y₁ y₂, (passageTime ω A (c, y) : ℝ≥0∞)
  have hnorm : ∀ y ∈ Finset.Icc y₁ y₂, ‖toPlane ((c, y) - A)‖ ≤ R * s :=
    fun y hy ↦ LocalShapeMeanAux.column_norm_le A c y₁ y₂ y D K s hc hy₁ hy₂ hy
  have hgood : ∀ ω, ω ∉ E → f ω ≤ ENNReal.ofReal ((η / 3) * s) := by
    intro ω hω
    refine iSup_le fun y ↦ iSup_le fun hy ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_of_not_gt (fun h ↦ hω ⟨(c, y), hnorm y hy, h⟩)
  have hμb : ∀ y ∈ Finset.Icc y₁ y₂, μ.1 (toPlane ((c, y) - A)) ≤ b * s := by
    intro y hy
    calc
      _ ≤ β * ‖toPlane ((c, y) - A)‖ := hμβ _
      _ ≤ β * (R * s) := mul_le_mul_of_nonneg_left (hnorm y hy) hβ
      _ = b * s := (mul_assoc _ _ _).symm
  have hbad : ∀ ω, ω ∈ E → f ω ≤ ENNReal.ofReal ((L + b) * s) +
      ENNReal.ofReal (L * s)⁻¹ * t ω ^ 2 := by
    intro ω _
    exact LocalShapeMeanAux.column_error_le_quadratic μ A c y₁ y₂ L b s hL hb hspos hμb ω
  have hmoment : ∫⁻ ω, t ω ^ 2 ∂P ≤ ENNReal.ofReal (M * s ^ 2) :=
    LocalShapeMeanAux.column_second_moment_scaled P hiid hI A c y₁ y₂ R s
      (mul_nonneg hR.le hspos.le)
      (LocalShapeMeanAux.column_length_le A c y₁ y₂ D K s hspos.le hK.le hc hy₁ hy₂)
  have hbound := LocalShapeMeanAux.lintegral_truncation P f t E hE
    ((η / 3) * s) ((L + b) * s) (L * s)⁻¹ (M * s ^ 2) δ
    (by positivity) (by positivity) (by positivity) (by positivity) hδ.le
    hgood hbad (hprob s hs₀ A) hmoment
  have halgebra : (η / 3) * s + (L + b) * s * δ + (L * s)⁻¹ * (M * s ^ 2) =
      (η / 3 + (L + b) * δ + M / L) * s := by
    field_simp [hL.ne', hspos.ne']
  rw [halgebra] at hbound
  exact hbound.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hparameters hspos.le))

end AhlbergHoffman.Ordinary
