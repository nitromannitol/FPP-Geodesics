/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.ReferenceBound
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.UnmarkedSource
import Mathlib.Tactic

/-! # The phased row datum at a selected cut

The phased effective gauge of the column wall `j` at a cut occurrence `v` is the interpolated
phased gauge at the row center `c` plus the raw occurrence cost from `c` to `v`. For the access
world the phased interpolated gauge is the access gauge of the wall label `⟨1, j⟩`
(`phasedInterpolatedGauge_eq_gauge`). With `c` and `v` in the window, both terms are suprema of
the gauge envelope, so the datum is within `a_n · objective` of the centering
(`abs_effective_sub_le_objective`). Hence it is within `λ n` once the objective is bounded by a mark
error that the cut event controls (`contact_effective_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem phasedInterpolatedGauge_eq_gauge (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) (u : ℝ) :
    Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I (RealizedAccess.world o) j ω u =
      RealizedAccess.gauge hPF hp hMoment hμ I o ⟨1, j⟩ ω u := by
  unfold Improvement.phasedInterpolatedGauge RealizedAccess.gauge
  rw [road_wall_eq]
  congr 1

/-- **The gauge plus a window raw cost is at most `a_n` times the cell's objective.** -/
theorem abs_effective_sub_le_objective (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (c : ℤ × ℤ) (ω : I.Ω)
    (hV : RealizedAccess.localV hPF hp hMoment hμ D I o c ω =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω)
    {l : RoadLabel} (hl : l ∈ nearLabels D.labelRadius c) {u v : ℝ}
    (hu : RealizedAccess.InWindow I o D.window l c ω u)
    (hv : RealizedAccess.InWindow I o D.window l c ω v) :
    |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u +
        P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o l ω) u v -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      gaugeNorm D I * (RealizedAccess.objective hPF hp hMoment hμ D I o c ω : ℝ) := by
  have h1 : ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
      RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ)
        (_ : RealizedAccess.InWindow I o D.window ℓ c ω u),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ => ⨆ (u : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c ω u),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) (fun _ _ => bot_le) hl)
    exact le_iSup₂ (f := fun (u : ℝ) (_ : RealizedAccess.InWindow I o D.window l c ω u) =>
      ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) u hu
  have h2 : ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
      (RealizedAccess.road I o l ω) u v| ≤
      ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
          RealizedAccess.InWindow I o D.window ℓ c ω t),
          ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
            (RealizedAccess.road I o ℓ ω) u t| := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ => ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
        RealizedAccess.InWindow I o D.window ℓ c ω t),
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o ℓ ω) u t|) (fun _ _ => bot_le) hl)
    refine le_trans ?_ (le_iSup _ u)
    refine le_trans ?_ (le_iSup _ v)
    exact le_iSup (fun (_ : RealizedAccess.InWindow I o D.window l c ω u ∧
      RealizedAccess.InWindow I o D.window l c ω v) =>
        ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o l ω) u v|) ⟨hu, hv⟩
  have hterm := add_le_add h1 h2
  have hfin := gaugeEnvelope_lt_top hPF hp hMoment hμ D I o c ω
  have hsum_eq : RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω =
      (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ)
        (_ : RealizedAccess.InWindow I o D.window ℓ c ω u),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) +
      ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
          RealizedAccess.InWindow I o D.window ℓ c ω t),
          ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
            (RealizedAccess.road I o ℓ ω) u t| := rfl
  rw [← hsum_eq] at hterm
  have hreal : |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
      RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| +
      |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
        (RealizedAccess.road I o l ω) u v| ≤
      (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω).toReal := by
    have := ENNReal.toReal_mono hfin.ne hterm
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _)] at this
  have htri : |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u +
        P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o l ω) u v -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| +
      |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
        (RealizedAccess.road I o l ω) u v| := by
    rw [show RealizedAccess.gauge hPF hp hMoment hμ I o l ω u +
        P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o l ω) u v -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o =
      (RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o) +
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
        (RealizedAccess.road I o l ω) u v by ring]
    exact abs_add_le _ _
  have hpos : 0 < gaugeNorm D I := by
    unfold gaugeNorm
    exact Real.rpow_pos_of_pos (by exact_mod_cast I.n.pos) _
  have h3 := le_mul_jointObjective_right (β := I.β) hpos (cellEnvelope (I.Q F)
    (RealizedAccess.cell I o) (phaseSet I) (cellBox c D.supportRadius)
    (RealizedAccess.localU hPF hp hMoment hμ D I o c))
    (fun ω => (RealizedAccess.localV hPF hp hMoment hμ D I o c ω).toNNReal) ω
  have h4 : ((fun ω => (RealizedAccess.localV hPF hp hMoment hμ D I o c ω).toNNReal) ω : ℝ) =
      (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω).toReal := by
    simp only [hV, ENNReal.coe_toNNReal_eq_toReal]
  rw [h4] at h3
  exact htri.trans (hreal.trans h3)

/-- **A window effective gauge at the selected cut is within `λ n` of the centering.** -/
theorem contact_effective_le (D : AccessDesign) (hlabel : D.labelRadius = 4)
    (I : Run P p S) (o : Fin 2) (ω : I.Ω) (c c₀ : ℤ × ℤ) {lam : ℝ}
    (hV : RealizedAccess.localV hPF hp hMoment hμ D I o c ω =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω)
    (hobj : RealizedAccess.objective hPF hp hMoment hμ D I o c ω ≤
      RealizedAccess.markError hPF hp hMoment hμ D I o c₀ ω)
    (hmark : (RealizedAccess.markError hPF hp hMoment hμ D I o c₀ ω : ℝ) ≤
      lam * (I.n : ℝ) / gaugeNorm D I)
    {l : RoadLabel} (hl : l ∈ nearLabels 4 c) {u v : ℝ}
    (hu : RealizedAccess.InWindow I o D.window l c ω u)
    (hv : RealizedAccess.InWindow I o D.window l c ω v) :
    |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u +
        P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o l ω) u v -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤ lam * (I.n : ℝ) := by
  have hpos : 0 < gaugeNorm D I := by
    unfold gaugeNorm
    exact Real.rpow_pos_of_pos (by exact_mod_cast I.n.pos) _
  have h1 := abs_effective_sub_le_objective hPF hp hMoment hμ D I o c ω hV (hlabel ▸ hl) hu hv
  have hobj' : (RealizedAccess.objective hPF hp hMoment hμ D I o c ω : ℝ) ≤
      (RealizedAccess.markError hPF hp hMoment hμ D I o c₀ ω : ℝ) := by exact_mod_cast hobj
  calc _ ≤ gaugeNorm D I * (RealizedAccess.objective hPF hp hMoment hμ D I o c ω : ℝ) := h1
    _ ≤ gaugeNorm D I * (lam * (I.n : ℝ) / gaugeNorm D I) :=
        mul_le_mul_of_nonneg_left (hobj'.trans hmark) hpos.le
    _ = lam * (I.n : ℝ) := by field_simp

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
