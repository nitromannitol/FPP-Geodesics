/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
import Mathlib.Tactic

/-! # Centered gauges by interpolation

The gauge on a road interpolates its marks (`P2.interpolatedGauge`): at `k = ⌊clock u⌋`,
`g(u) − m = (g_k − m) + Q(cut_k, u) − (clock u − k)(Q(cut_k, cut_{k+1}) − (g_{k+1} − m) + (g_k − m))`.
Since `0 ≤ clock u − k ≤ 1`, the centered gauge at an occurrence of the window is at most three
centered marked gauges and two raw costs, all on the window enlarged by `2` (`centeredGauge_le`).
So the mean of the window suprema is at most three times the marked bound plus twice the raw bound
(`centered_gauge_envelope_of`), the raw window suprema being measurable.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem abs_interp_le (a b c d θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |a + b - θ * (c - d + a)| ≤ |a| + |a| + |d| + |b| + |c| := by
  have hθ : |θ * (c - d + a)| ≤ |c| + |d| + |a| := by
    rw [abs_mul, abs_of_nonneg h0]
    calc θ * |c - d + a| ≤ 1 * |c - d + a| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ |c| + |d| + |a| := by
          rw [one_mul]
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  calc |a + b - θ * (c - d + a)| ≤ |a + b| + |θ * (c - d + a)| := abs_sub _ _
    _ ≤ |a| + |b| + (|c| + |d| + |a|) := add_le_add (abs_add_le _ _) hθ
    _ = _ := by ring

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The centered gauge at an occurrence of the window** is at most three centered marked gauges
and two raw costs on the window enlarged by `2`. -/
theorem centeredGauge_le (I : Run P p S) (o : Fin 2) (L : ℕ) (ℓ : RoadLabel) (c : ℤ × ℤ)
    (σ : I.Ω) {u : ℝ} (hu : RealizedAccess.InWindow I o L ℓ c σ u) :
    ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      3 * (⨆ (k : ℤ) (_ : (k : ℝ) ∈ Set.Icc
          (RealizedAccess.centerLevel I o ℓ c σ - ((L + 2 : ℕ) : ℝ))
          (RealizedAccess.centerLevel I o ℓ c σ + ((L + 2 : ℕ) : ℝ))),
        ENNReal.ofReal |RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ σ k -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) +
      2 * (⨆ (u' : ℝ) (t : ℝ) (_ : RealizedAccess.InWindow I o (L + 2) ℓ c σ u' ∧
          RealizedAccess.InWindow I o (L + 2) ℓ c σ t),
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o σ)
          (RealizedAccess.road I o ℓ σ) u' t|) := by
  set m := RealizedAccess.gaugeCentering hPF hp hMoment hμ I o with hm
  set R := RealizedAccess.road I o ℓ σ with hR
  set env := RealizedAccess.environment I o σ with henv
  set g := RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ σ with hgdef
  set cl := RealizedAccess.centerLevel I o ℓ c σ with hcl
  set Ms := ⨆ (k : ℤ) (_ : (k : ℝ) ∈ Set.Icc (cl - ((L + 2 : ℕ) : ℝ)) (cl + ((L + 2 : ℕ) : ℝ))),
    ENNReal.ofReal |g k - m| with hMs
  set Rs := ⨆ (u' : ℝ) (t : ℝ) (_ : RealizedAccess.InWindow I o (L + 2) ℓ c σ u' ∧
      RealizedAccess.InWindow I o (L + 2) ℓ c σ t),
    ENNReal.ofReal |P2.rawOccurrenceCost I.f.h env R u' t| with hRs
  have hwin : R.1.2 u ∈ Icc (cl - L) (cl + L) := hu
  set k := ⌊R.1.2 u⌋ with hk
  have hk1 : (k : ℝ) ≤ R.1.2 u := Int.floor_le _
  have hk2 : R.1.2 u < k + 1 := Int.lt_floor_add_one _
  have hg : RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u - m =
      (g k - m) + P2.rawOccurrenceCost I.f.h env R (cutParameter R k) u -
        (R.1.2 u - k) * (P2.rawOccurrenceCost I.f.h env R (cutParameter R k)
          (cutParameter R (k + 1)) - (g (k + 1) - m) + (g k - m)) := by
    simp only [RealizedAccess.gauge, P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod]
    ring
  have hreal := abs_interp_le (g k - m) (P2.rawOccurrenceCost I.f.h env R (cutParameter R k) u)
    (P2.rawOccurrenceCost I.f.h env R (cutParameter R k) (cutParameter R (k + 1)))
    (g (k + 1) - m) (R.1.2 u - k) (by linarith) (by linarith)
  have hwk : ∀ x : ℝ, (k : ℝ) ≤ x → x ≤ k + 1 →
      x ∈ Icc (cl - ((L + 2 : ℕ) : ℝ)) (cl + ((L + 2 : ℕ) : ℝ)) := by
    intro x hx1 hx2
    push_cast
    constructor <;> linarith [hwin.1, hwin.2]
  have hM1 : ENNReal.ofReal |g k - m| ≤ Ms :=
    le_iSup₂_of_le (f := fun (j : ℤ) (_ : (j : ℝ) ∈ Set.Icc (cl - ((L + 2 : ℕ) : ℝ))
      (cl + ((L + 2 : ℕ) : ℝ))) => ENNReal.ofReal |g j - m|) k (hwk _ le_rfl (by linarith)) le_rfl
  have hM2 : ENNReal.ofReal |g (k + 1) - m| ≤ Ms :=
    le_iSup₂_of_le (f := fun (j : ℤ) (_ : (j : ℝ) ∈ Set.Icc (cl - ((L + 2 : ℕ) : ℝ))
      (cl + ((L + 2 : ℕ) : ℝ))) => ENNReal.ofReal |g j - m|) (k + 1)
      (by rw [Int.cast_add, Int.cast_one]; exact hwk _ (by linarith) le_rfl) le_rfl
  have hcut (t : ℝ) (ht1 : (k : ℝ) ≤ t) (ht2 : t ≤ k + 1) :
      RealizedAccess.InWindow I o (L + 2) ℓ c σ (cutParameter R t) := by
    show R.1.2 (cutParameter R t) ∈ Icc (cl - ((L + 2 : ℕ) : ℝ)) (cl + ((L + 2 : ℕ) : ℝ))
    rw [P1.clock_cutParameter]
    exact hwk t ht1 ht2
  have hu2 : RealizedAccess.InWindow I o (L + 2) ℓ c σ u := hwk _ hk1 hk2.le
  have hR1 : ENNReal.ofReal |P2.rawOccurrenceCost I.f.h env R (cutParameter R k) u| ≤ Rs :=
    le_iSup_of_le (cutParameter R k) (le_iSup_of_le u (le_iSup_of_le
      ⟨hcut k le_rfl (by linarith), hu2⟩ le_rfl))
  have hR2 : ENNReal.ofReal |P2.rawOccurrenceCost I.f.h env R (cutParameter R k)
      (cutParameter R (k + 1))| ≤ Rs :=
    le_iSup_of_le (cutParameter R k) (le_iSup_of_le (cutParameter R (k + 1)) (le_iSup_of_le
      ⟨hcut k le_rfl (by linarith), hcut (k + 1) (by linarith) le_rfl⟩ le_rfl))
  rw [hg]
  calc _ ≤ ENNReal.ofReal (|g k - m| + |g k - m| + |g (k + 1) - m| +
        |P2.rawOccurrenceCost I.f.h env R (cutParameter R k) u| +
        |P2.rawOccurrenceCost I.f.h env R (cutParameter R k) (cutParameter R (k + 1))|) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal |g k - m| + ENNReal.ofReal |g k - m| + ENNReal.ofReal |g (k + 1) - m| +
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h env R (cutParameter R k) u| +
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h env R (cutParameter R k)
          (cutParameter R (k + 1))| := by
        rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    _ ≤ Ms + Ms + Ms + Rs + Rs :=
        add_le_add (add_le_add (add_le_add (add_le_add hM1 hM1) hM2) hR1) hR2
    _ = 3 * Ms + 2 * Rs := by ring

/-- **The window suprema of the centered gauges**, from the marked and raw bounds on
the window enlarged by `2`. -/
theorem centered_gauge_envelope_of (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {Ca Cc X : ℝ} (hCa : 0 ≤ Ca)
    (hCc : 0 ≤ Cc) (hX : 0 ≤ X)
    (hA : ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) u ∧
          RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) t),
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h
          (RealizedAccess.environment I o (withPhases I π ω))
          (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|) ∂I.Q F ≤ ENNReal.ofReal (Ca * X))
    (hM : ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (k : ℤ)
        (_ : (k : ℝ) ∈ Set.Icc
          (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - ((D.window + 2 : ℕ) : ℝ))
          (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) + ((D.window + 2 : ℕ) : ℝ))),
        ENNReal.ofReal |RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) k -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
        ENNReal.ofReal (Cc * X)) :
    ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ)
        (_ : RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) u),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) u -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
      ENNReal.ofReal ((3 * Cc + 2 * Ca) * X) := by
  have hmR : Measurable (fun ω => ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) u ∧
        RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) t),
      ENNReal.ofReal |P2.rawOccurrenceCost I.f.h
        (RealizedAccess.environment I o (withPhases I π ω))
        (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|) :=
    Finset.measurable_sum _ fun ℓ _ =>
      (measurable_rawCostSup { D with window := D.window + 2 } I o c ℓ).comp
        (measurable_withPhases I π)
  calc _ ≤ ∫⁻ ω, (3 * (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (k : ℤ)
        (_ : (k : ℝ) ∈ Set.Icc
          (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - ((D.window + 2 : ℕ) : ℝ))
          (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) + ((D.window + 2 : ℕ) : ℝ))),
        ENNReal.ofReal |RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) k -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) +
      2 * (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) u ∧
          RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) t),
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h
          (RealizedAccess.environment I o (withPhases I π ω))
          (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|)) ∂I.Q F := by
        refine lintegral_mono fun ω => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ℓ _ => iSup₂_le fun u hu =>
          centeredGauge_le hPF hp hMoment hμ I o D.window ℓ c (withPhases I π ω) hu
    _ = 3 * ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (k : ℤ)
        (_ : (k : ℝ) ∈ Set.Icc
          (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - ((D.window + 2 : ℕ) : ℝ))
          (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) + ((D.window + 2 : ℕ) : ℝ))),
        ENNReal.ofReal |RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) k -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F +
      2 * ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) u ∧
          RealizedAccess.InWindow I o (D.window + 2) ℓ c (withPhases I π ω) t),
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h
          (RealizedAccess.environment I o (withPhases I π ω))
          (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|) ∂I.Q F := by
        rw [lintegral_add_right _ (hmR.const_mul 2), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul _ hmR]
    _ ≤ 3 * ENNReal.ofReal (Cc * X) + 2 * ENNReal.ofReal (Ca * X) := by gcongr
    _ = ENNReal.ofReal ((3 * Cc + 2 * Ca) * X) := by
        have e3 : (3 : ℝ≥0∞) * ENNReal.ofReal (Cc * X) = ENNReal.ofReal (3 * (Cc * X)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
        have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (Ca * X) = ENNReal.ofReal (2 * (Ca * X)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [e3, e2, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hCc hX))
          (mul_nonneg (by norm_num) (mul_nonneg hCa hX))]
        congr 1
        ring

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
