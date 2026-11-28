/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Envelope
import Mathlib.Tactic

/-! # Window domination of the access envelope at a phase template

The almost-sure window domination of the access envelope, for the template's own environment and
roads. At a template
the center level of a label is given by the template's phase, so every window occurrence lies in the
marked window starting at `envelopeWindowStart` (`inWindow_marked'`). On the calibration's edge
domination event (transported by the environment's measure preservation) the corrected costs in a window
are at most `5 Σ defects + 6 Σ errors` (`corrected_window_bound`), and the gauges of two labels at a
common point differ by at most the sum of their window bounds (`interpolation_error_window`; the
centered potentials and the common marked error cancel).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
  AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- **Window occurrences at a template lie in the marked window.** -/
theorem inWindow_marked' (I : Run P p S) (o : Fin 2) (W : ℕ) (ℓ : RoadLabel) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) {u : ℝ}
    (hu : RealizedAccess.InWindow I o W ℓ c (withPhases I π ω) u) :
    (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 u ∈
      Icc (RealizedAccess.envelopeWindowStart I o W ℓ c π : ℝ)
        ((RealizedAccess.envelopeWindowStart I o W ℓ c π + windowSpan W : ℤ) : ℝ) := by
  have hd : Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω) =
      Gauges.nominalOrigin I (RealizedAccess.copy I o ℓ) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ)))
          (fixedPhase I (RealizedAccess.copy I o ℓ) π) := by
    unfold Gauges.displacement
    rw [phase_withPhases]
  have hA : RealizedAccess.envelopeWindowStart I o W ℓ c π =
      ⌊RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - W⌋ := by
    simp only [RealizedAccess.envelopeWindowStart, RealizedAccess.centerLevel, hd]
  unfold RealizedAccess.InWindow at hu
  rw [hA]
  set cl := RealizedAccess.centerLevel I o ℓ c (withPhases I π ω)
  have hlo := Int.floor_le (cl - W)
  have hhi := Int.lt_floor_add_one (cl - W)
  simp only [windowSpan]
  push_cast
  constructor <;> linarith [hu.1, hu.2]

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem windowDefects_eq (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) (ω : I.Ω) :
    RealizedAccess.envelopeWindowDefects hPF hp hMoment hμ D I o c π ℓ ω =
      ∑ k ∈ Finset.Icc (RealizedAccess.envelopeWindowStart I o D.window ℓ c π)
        (RealizedAccess.envelopeWindowStart I o D.window ℓ c π + windowSpan D.window),
        markedDefect (Gauges.calibration hPF hp hMoment hμ I.f)
          (RealizedAccess.environment I o (withPhases I π ω))
          (RealizedAccess.road I o ℓ (withPhases I π ω)) k := by
  unfold RealizedAccess.envelopeWindowDefects RealizedAccess.envelopePeriodDefect markedDefect
  push_cast
  rfl

/-- **Window domination of the access envelope** at a phase template. -/
theorem accessEnvelope_window_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F,
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) ≤
        (D.mult : ℝ≥0∞) * (1 + 2 * ((nearLabels D.labelRadius c).card : ℝ≥0∞)) *
          ∑ ℓ ∈ nearLabels D.labelRadius c,
            ENNReal.ofReal (RealizedAccess.envelopeWindowBound hPF hp hMoment hμ D I o c π ℓ ω) := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I (RealizedAccess.world o)
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_edge_domination] with ω hω
  set σ := withPhases I π ω
  set B := Gauges.calibration hPF hp hMoment hμ I.f
  set env := RealizedAccess.environment I o σ
  set b := fun ℓ => RealizedAccess.envelopeWindowBound hPF hp hMoment hμ D I o c π ℓ ω
  set J := nearLabels D.labelRadius c
  set r := RealizedAccess.envelopeCommonError hPF hp hMoment hμ I o c σ
  have hed : env = Gauges.environment I (RealizedAccess.world o) ω :=
    environment_withPhases I _ _ π ω
  have hdom (ℓ : RoadLabel) (k : ℤ) :
      B env 0 ((RealizedAccess.road I o ℓ σ).1.1 (k + 1)) -
        B env 0 ((RealizedAccess.road I o ℓ σ).1.1 k) ≤
          (env ⟨s((RealizedAccess.road I o ℓ σ).1.1 k, (RealizedAccess.road I o ℓ σ).1.1 (k + 1)),
            (RealizedAccess.road I o ℓ σ).2.1 k⟩ : ℝ) := by
    rw [hed]
    exact (le_abs_self _).trans (hω _ _ ((RealizedAccess.road I o ℓ σ).2.1 k))
  have hD (ℓ : RoadLabel) : 0 ≤ RealizedAccess.envelopeWindowDefects hPF hp hMoment hμ D I o c π ℓ ω := by
    rw [windowDefects_eq]
    exact Finset.sum_nonneg fun k _ => intervalDefect_nonneg (hdom ℓ)
      (monotone_cutParameter _ (by exact_mod_cast (show k ≤ k + 1 by omega)))
  have hE (ℓ : RoadLabel) : 0 ≤ RealizedAccess.envelopeWindowErrors hPF hp hMoment hμ D I o c π ℓ ω :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hb (ℓ : RoadLabel) : 0 ≤ b ℓ :=
    add_nonneg (mul_nonneg (by norm_num) (hD ℓ)) (mul_nonneg (by norm_num) (hE ℓ))
  have herr (ℓ : RoadLabel) (u : ℝ) (hu : RealizedAccess.InWindow I o D.window ℓ c σ u) :
      |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
          centeredPotential I.f.h B env (RealizedAccess.road I o ℓ σ) u - r| ≤
        2 * RealizedAccess.envelopeWindowDefects hPF hp hMoment hμ D I o c π ℓ ω +
          3 * RealizedAccess.envelopeWindowErrors hPF hp hMoment hμ D I o c π ℓ ω := by
    rw [windowDefects_eq]
    exact interpolation_error_window I.f.h B env (RealizedAccess.road I o ℓ σ)
      (RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ σ) r _ _ (hdom ℓ)
      (inWindow_marked' I o D.window ℓ c π ω hu)
  have hcost (ℓ : RoadLabel) (u v : ℝ) (hu : RealizedAccess.InWindow I o D.window ℓ c σ u)
      (hv : RealizedAccess.InWindow I o D.window ℓ c σ v) :
      |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ σ u v| ≤ b ℓ := by
    have h := corrected_window_bound I.f.h B env (RealizedAccess.road I o ℓ σ)
      (RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ σ) r _ _ (hdom ℓ)
      (inWindow_marked' I o D.window ℓ c π ω hu) (inWindow_marked' I o D.window ℓ c π ω hv)
    simp only [b, RealizedAccess.envelopeWindowBound, windowDefects_eq]
    exact h
  have hswitch (ℓ ℓ' : RoadLabel) (u v : ℝ) (hu : RealizedAccess.InWindow I o D.window ℓ c σ u)
      (hv : RealizedAccess.InWindow I o D.window ℓ' c σ v)
      (huv : walkPoint (RealizedAccess.road I o ℓ σ) u = walkPoint (RealizedAccess.road I o ℓ' σ) v) :
      |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' σ v| ≤ b ℓ + b ℓ' := by
    have he := centeredPotential_eq_of_point_eq I.f.h B env _ _ u v huv
    have heu := herr ℓ u hu
    have hev := herr ℓ' v hv
    rw [he] at heu
    have ht := abs_sub
      (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
        centeredPotential I.f.h B env (RealizedAccess.road I o ℓ' σ) v - r)
      (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' σ v -
        centeredPotential I.f.h B env (RealizedAccess.road I o ℓ' σ) v - r)
    have hid : (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
        centeredPotential I.f.h B env (RealizedAccess.road I o ℓ' σ) v - r) -
        (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' σ v -
          centeredPotential I.f.h B env (RealizedAccess.road I o ℓ' σ) v - r) =
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' σ v := by ring
    rw [hid] at ht
    simp only [b, RealizedAccess.envelopeWindowBound]
    linarith only [ht, heu, hev, hD ℓ, hD ℓ', hE ℓ, hE ℓ']
  change (D.mult : ℝ≥0∞) * (_ + _) ≤ _
  have hfirst : (∑ ℓ ∈ J, ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c σ u ∧
        RealizedAccess.InWindow I o D.window ℓ c σ t),
        ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ σ u t|) ≤
      ∑ ℓ ∈ J, ENNReal.ofReal (b ℓ) := by
    apply Finset.sum_le_sum
    intro ℓ _
    exact iSup_le fun u => iSup_le fun t => iSup_le fun huv =>
      ENNReal.ofReal_le_ofReal (hcost ℓ u t huv.1 huv.2)
  have hsecond : (∑ ℓ ∈ J, ∑ ℓ' ∈ J, ⨆ (u : ℝ) (v : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c σ u ∧
        RealizedAccess.InWindow I o D.window ℓ' c σ v ∧
        walkPoint (RealizedAccess.road I o ℓ σ) u = walkPoint (RealizedAccess.road I o ℓ' σ) v),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ σ u -
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' σ v|) ≤
      ∑ ℓ ∈ J, ∑ ℓ' ∈ J, (ENNReal.ofReal (b ℓ) + ENNReal.ofReal (b ℓ')) := by
    apply Finset.sum_le_sum
    intro ℓ _
    apply Finset.sum_le_sum
    intro ℓ' _
    refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
    exact (ENNReal.ofReal_le_ofReal (hswitch ℓ ℓ' u v huv.1 huv.2.1 huv.2.2)).trans_eq
      (ENNReal.ofReal_add (hb ℓ) (hb ℓ'))
  have ht := mul_le_mul (le_refl (D.mult : ℝ≥0∞)) (add_le_add hfirst hsecond) bot_le bot_le
  refine ht.trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
