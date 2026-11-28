/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.ContractionProperty
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AhlbergHoffman.Strict.Providers.StageA.NumericIteration
import AhlbergHoffman.Strict.Providers.StageA.FlatFace
import AhlbergHoffman.Strict.Providers.StageA.MomentMonotone

/-!
# Strict convexity from the contraction property

The reduction of strict convexity to the contraction property, with the common-neighbourhood and
scale calculation made explicit. The two road bounds are universally quantified hypotheses with
the types of `le_roadInfimum` and `roadInfimum_nonneg_le`. The contraction property itself is a
hypothesis.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.StageA

variable
    (hLower : ∀
      (P : Measure Config) [IsProbabilityMeasure P]
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hPF : IsIIDWeights P F)
      (p : ℝ) (_hp : 1 < p) (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
      (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
      (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (f : FlatFace μ),
      ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
        ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 0 1) + (g.s : ℝ) • g.frame.symm (Pi.single 1 1))) →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 1 1) + (g.s : ℝ) • g.frame.symm (Pi.single 0 1))) →
          (c : EReal) ≤ roadInfimum P f g n)
    (hUpper : ∀
      (P : Measure Config) [IsProbabilityMeasure P]
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hPF : IsIIDWeights P F)
      (p : ℝ) (_hp : 1 < p) (_hp₂ : p ≤ 2)
      (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
      (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
      (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (f : FlatFace μ),
      ∃ η : ℝ, 0 < η ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
    ∃ C : ℝ, 0 < C ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      0 ≤ roadInfimum P f g n ∧
      roadInfimum P f g n ≤
        ((C * (n : ℝ) ^ max (8 / (7 + p)) ((3 - p) / 2) : ℝ) : EReal))

include hLower hUpper

/-- The road bounds and the literal contraction property contradict the existence of a
flat face. The moment exponent here is already normalized to at most two. -/
theorem false_of_flatFace_of_contraction_of_bounds
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ)
    (hContraction : ContractionProperty P μ) : False := by
  obtain ⟨ηL, c, hηL, hc, hL⟩ :=
    hLower P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨ηU, hηU, hU⟩ :=
    hUpper P F hPF p hp hp₂ hMoment hAtom μ hμ f
  obtain ⟨D, g, hv, hw, hs, qC, NC, ρ, hρ, hρhalf, hstep⟩ :=
    hContraction f (min ηL ηU) (lt_min hηL hηU)
  obtain ⟨NL, hlow⟩ := hL g
    (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
    (hs.trans_le (min_le_left _ _))
  obtain ⟨C, _, qU, NU, hupp⟩ := hU g
    (hv.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _))
    (hs.trans_le (min_le_right _ _))
  let T : ℕ+ := max NL (max NC NU)
  let n₀ : ℕ+ := qC * qU * T
  let n (k : ℕ) : ℕ+ := D ^ k * n₀
  have hT : T ≤ n₀ := le_mul_of_one_le_left' (show (1 : ℕ+) ≤ qC * qU from one_le)
  have hn (k : ℕ) : n₀ ≤ n k :=
    le_mul_of_one_le_left' (show (1 : ℕ+) ≤ D ^ k from one_le)
  have hNL (k : ℕ) : NL ≤ n k := (le_max_left _ _).trans (hT.trans (hn k))
  have hNC (k : ℕ) : NC ≤ n k :=
    ((le_max_left NC NU).trans (le_max_right NL (max NC NU))).trans (hT.trans (hn k))
  have hNU : NU ≤ n₀ :=
    ((le_max_right NC NU).trans (le_max_right NL (max NC NU))).trans hT
  have hqC (k : ℕ) : (qC : ℕ) ∣ (n k : ℕ) := by
    dsimp [n, n₀]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hqU : (qU : ℕ) ∣ (n₀ : ℕ) := by
    dsimp [n₀]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl (k : ℕ) : (c : EReal) ≤ roadInfimum P f g (n k) := by
    obtain ⟨hA, hB, _⟩ := hstep (n k) (hqC k) (hNC k)
    exact hlow (n k) (hNL k) hA hB
  have hr (k : ℕ) : roadInfimum P f g (n (k + 1)) ≤
      (ρ : EReal) * roadInfimum P f g (n k) := by
    have heq : n (k + 1) = D * n k := by
      dsimp [n]
      rw [pow_succ]
      ac_rfl
    rw [heq]
    exact (hstep (n k) (hqC k) (hNC k)).2.2
  apply no_finite_positive_contraction (fun k => roadInfimum P f g (n k)) c
    (C * (n₀ : ℝ) ^ max (8 / (7 + p)) ((3 - p) / 2)) ρ
    hc hρ (hρhalf.trans (by norm_num)) hl
  · simpa only [n, pow_zero, one_mul] using (hupp n₀ hqU hNU).2
  · exact hr

/-- Conditional Stage A reduction with the exact two road-bound types as explicit
hypotheses. No finiteness, regularity, or exponent premise is added to the shape inputs. -/
theorem strictConvex_of_contraction_of_bounds
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (hContraction : ContractionProperty P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} := by
  by_contra hsc
  obtain ⟨f⟩ := nonempty_flatFace_of_not_strictConvex μ hsc
  have hp' : 1 < min p 2 := lt_min hp (by norm_num)
  have hMoment' : ∫⁻ t, (t : ℝ≥0∞) ^ min p 2 ∂F < ∞ :=
    lintegral_rpow_lt_top_of_le F (zero_lt_one.trans hp').le (min_le_left p 2) hMoment
  exact false_of_flatFace_of_contraction_of_bounds hLower hUpper P F hPF (min p 2) hp' (min_le_right p 2)
    hMoment' hAtom μ hμ f hContraction

end AhlbergHoffman.Strict.Providers.StageA
