/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.SupMeasurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Codes
import Mathlib.Tactic

/-! # Measurability of the access and gauge envelopes

A label's window `{u | clock u ∈ [ℓ − L, ℓ + L]}` is the interval between the first parameter at
level `ℓ − L` and the last at level `ℓ + L` (`inWindow_iff`), whose endpoints are measurable. The
corrected costs, gauges and raw costs are continuous in the occurrence coordinates and measurable at
measurable coordinates. The suprema in the envelopes are then measurable by
`measurable_iSup_window` (the common-point condition is the zero set of the distance of the two walk
points).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Windows -/

/-- First parameter of a label's window. -/
def winLo (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel) (c : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  cutParameter (RealizedAccess.road I o l ω) (RealizedAccess.centerLevel I o l c ω - L)

/-- Last parameter of a label's window. -/
def winHi (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel) (c : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  P1.lastParameter (RealizedAccess.road I o l ω) (RealizedAccess.centerLevel I o l c ω + L)

theorem inWindow_iff (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel) (c : ℤ × ℤ) (ω : I.Ω)
    (u : ℝ) : RealizedAccess.InWindow I o L l c ω u ↔ u ∈ Icc (winLo I o L l c ω) (winHi I o L l c ω) := by
  unfold RealizedAccess.InWindow winLo winHi
  rw [Set.mem_Icc, Set.mem_Icc, P1.cutParameter_le_iff, P1.le_lastParameter_iff]

theorem winLo_le_winHi (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel) (c : ℤ × ℤ)
    (ω : I.Ω) : winLo I o L l c ω ≤ winHi I o L l c ω :=
  P1.cutParameter_le_lastParameter _ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])

theorem measurable_road' (I : Run P p S) (o : Fin 2) (l : RoadLabel) : Measurable (RealizedAccess.road I o l) :=
  Recipes.Integrator.measurable_road I _ _

theorem measurable_centerLevel (I : Run P p S) (o : Fin 2) (l : RoadLabel) (c : ℤ × ℤ) :
    Measurable (RealizedAccess.centerLevel I o l c) :=
  PilotPrimary.measurable_of_displacement I (RealizedAccess.copy I o l) (fun d =>
    let x := Gauges.meshPoint I (RealizedAccess.world o) (toPlane d)
    if l.family = 0 then (c.1 : ℝ) + 1/2 - x.1 else (c.2 : ℝ) + 1/2 - x.2)

theorem measurable_winLo (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel) (c : ℤ × ℤ) :
    Measurable (winLo I o L l c) :=
  -- Elaborated without the expected type, so that `Measurable.comp` does not first try to match
  -- `winLo` against a composition with an unknown inner function.
  (P1.measurable_cutParameter.comp
    ((measurable_road' I o l).prodMk ((measurable_centerLevel I o l c).sub_const _)) :)

theorem measurable_winHi (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel) (c : ℤ × ℤ) :
    Measurable (winHi I o L l c) :=
  (P1.measurable_lastParameter.comp
    ((measurable_road' I o l).prodMk ((measurable_centerLevel I o l c).add_const _)) :)

/-! ### Continuity and measurability of the windowed functions -/

theorem continuous_signedOccurrencePrimitive (h : Plane →L[ℝ] ℝ) (env : Config)
    (R : ParametrizedWalk) : Continuous (P2.signedOccurrencePrimitive h env R) := by
  have heq : P2.signedOccurrencePrimitive h env R = Roads.interpolateSequence
      (fun i => Roads.costPrimitive env R i - h (toPlane (R.1.1 i))) :=
    funext (P2.signedOccurrencePrimitive_eq_interpolateSequence h env R)
  rw [heq]
  exact Roads.continuous_interpolateSequence _

theorem continuous_rawOccurrenceCost₂ (h : Plane →L[ℝ] ℝ) (env : Config) (R : ParametrizedWalk) :
    Continuous (fun x : ℝ × ℝ => P2.rawOccurrenceCost h env R x.1 x.2) := by
  have hp := continuous_signedOccurrencePrimitive h env R
  exact (hp.comp continuous_snd).sub (hp.comp continuous_fst)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem continuous_gauge (I : Run P p S) (o : Fin 2) (l : RoadLabel) (ω : I.Ω) :
    Continuous (RealizedAccess.gauge hPF hp hMoment hμ I o l ω) :=
  P2.continuous_interpolatedGauge _ _ _ _

theorem measurable_gauge' (I : Run P p S) (o : Fin 2) (l : RoadLabel) {u : I.Ω → ℝ}
    (hu : Measurable u) : Measurable (fun ω => RealizedAccess.gauge hPF hp hMoment hμ I o l ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (PilotPrimary.measurable_env I _) (measurable_road' I o l)
    (fun k => PilotPrimary.measurable_phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o l k)) hu

theorem continuous_correctedCost (I : Run P p S) (o : Fin 2) (l : RoadLabel) (ω : I.Ω) :
    Continuous (fun x : ℝ × ℝ => RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω x.1 x.2) := by
  have hg := continuous_gauge hPF hp hMoment hμ I o l ω
  exact ((continuous_rawOccurrenceCost₂ _ _ _).sub (hg.comp continuous_snd)).add
    (hg.comp continuous_fst)

theorem measurable_correctedCost (I : Run P p S) (o : Fin 2) (l : RoadLabel) {u v : I.Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω => RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω (u ω) (v ω)) :=
  ((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (PilotPrimary.measurable_env I _) (measurable_road' I o l)
      hu hv).sub (measurable_gauge' hPF hp hMoment hμ I o l hv)).add
    (measurable_gauge' hPF hp hMoment hμ I o l hu)

/-! ### The access envelope -/

theorem measurable_costSup (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (l : RoadLabel) :
    Measurable (fun ω => ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window l c ω u ∧ RealizedAccess.InWindow I o D.window l c ω t),
      ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω u t|) := by
  simp only [inWindow_iff]
  exact measurable_iSup_window₂ (measurable_winLo I o _ l c) (measurable_winHi I o _ l c)
    (winLo_le_winHi I o _ l c)
    (fun ω => ENNReal.continuous_ofReal.comp
      (continuous_abs.comp (continuous_correctedCost hPF hp hMoment hμ I o l ω)))
    (fun hu hv => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_correctedCost hPF hp hMoment hμ I o l hu hv)))

theorem measurable_switchSup (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (l l' : RoadLabel) :
    Measurable (fun ω => ⨆ (u : ℝ) (v : ℝ)
      (_ : RealizedAccess.InWindow I o D.window l c ω u ∧ RealizedAccess.InWindow I o D.window l' c ω v ∧
        walkPoint (RealizedAccess.road I o l ω) u = walkPoint (RealizedAccess.road I o l' ω) v),
      ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u - RealizedAccess.gauge hPF hp hMoment hμ I o l' ω v|) := by
  simp only [inWindow_iff, ← dist_eq_zero (x := walkPoint (RealizedAccess.road I o l _) _)]
  exact measurable_iSup_window (measurable_winLo I o _ l c) (measurable_winHi I o _ l c)
    (measurable_winLo I o _ l' c) (measurable_winHi I o _ l' c) (winLo_le_winHi I o _ l c)
    (winLo_le_winHi I o _ l' c)
    (fun ω => ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (((continuous_gauge hPF hp hMoment hμ I o l ω).comp continuous_fst).sub
        ((continuous_gauge hPF hp hMoment hμ I o l' ω).comp continuous_snd))))
    (fun hu hv => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((measurable_gauge' hPF hp hMoment hμ I o l hu).sub
        (measurable_gauge' hPF hp hMoment hμ I o l' hv))))
    (fun _ _ _ => dist_nonneg)
    (fun ω => ((Recipes.Integrator.LinkCoding.continuous_walkPoint _).comp continuous_fst).dist
      ((Recipes.Integrator.LinkCoding.continuous_walkPoint _).comp continuous_snd))
    (fun hu hv => (P1.measurable_walkPoint.comp ((measurable_road' I o l).prodMk hu) :).dist
      (P1.measurable_walkPoint.comp ((measurable_road' I o l').prodMk hv) :))

/-- **The access envelope is measurable.** -/
theorem measurable_accessEnvelope (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) :
    Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c) := by
  unfold RealizedAccess.accessEnvelope
  refine Measurable.const_mul ?_ _
  refine (Finset.measurable_sum _ fun l _ => measurable_costSup hPF hp hMoment hμ D I o c l).add ?_
  exact Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun l' _ =>
    measurable_switchSup hPF hp hMoment hμ D I o c l l'

/-! ### The gauge envelope -/

theorem measurable_centeredGaugeSup (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (l : RoadLabel) :
    Measurable (fun ω => ⨆ (u : ℝ) (_ : RealizedAccess.InWindow I o D.window l c ω u),
      ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) := by
  simp only [inWindow_iff]
  exact measurable_iSup_window₁ (measurable_winLo I o _ l c) (measurable_winHi I o _ l c)
    (winLo_le_winHi I o _ l c)
    (fun ω => ENNReal.continuous_ofReal.comp (continuous_abs.comp
      ((continuous_gauge hPF hp hMoment hμ I o l ω).sub continuous_const)))
    (fun hu => ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_gauge' hPF hp hMoment hμ I o l hu).sub_const _)))

theorem measurable_rawCostSup (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (l : RoadLabel) :
    Measurable (fun ω => ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window l c ω u ∧
        RealizedAccess.InWindow I o D.window l c ω t),
      ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
        (RealizedAccess.road I o l ω) u t|) := by
  simp only [inWindow_iff]
  exact measurable_iSup_window₂ (measurable_winLo I o _ l c) (measurable_winHi I o _ l c)
    (winLo_le_winHi I o _ l c)
    (fun ω => ENNReal.continuous_ofReal.comp
      (continuous_abs.comp (continuous_rawOccurrenceCost₂ _ _ _)))
    (fun hu hv => ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (PilotPrimary.measurable_env I _)
        (measurable_road' I o l) hu hv)))

/-- **The gauge envelope is measurable.** -/
theorem measurable_gaugeEnvelope (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) :
    Measurable (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c) := by
  unfold RealizedAccess.gaugeEnvelope
  exact (Finset.measurable_sum _ fun l _ => measurable_centeredGaugeSup hPF hp hMoment hμ D I o c l).add
    (Finset.measurable_sum _ fun l _ => measurable_rawCostSup D I o c l)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
