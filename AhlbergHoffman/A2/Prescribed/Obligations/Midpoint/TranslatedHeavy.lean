/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.CondDistrib
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.TranslatedHeavyAux

/-!
# The translated (vii)(b) event
Part III, Section 4.4 ("On the translated (vii)(b) event at scale n, the old geodesic from w to every z outside D uses more than gamma n high internal bonds").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **The translated (vii)(b) event** (Part III, Section 4.4). With the constants `(t, δ, γ)` of A2 (vii), for every site `w`
the probability that every geodesic path from the inner boundary `∂(c_n + K_n)` to the outer boundary `∂(c_n + K_{2n})`, centred
at `c_n = w - n e₁`, has more than `γ` times its length bonds of weight `> t`, tends to `1` as `n → ∞`. -/
theorem tendsto_measure_translated_heavy (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (w : ℤ × ℤ) :
    ∃ t δ γ : ℝ, 0 < t ∧ 0 < δ ∧ 0 < γ ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      Tendsto (fun n : ℕ => P {ω | ∀ x y : ℤ × ℤ,
        max |(x - (w - ((n : ℤ), 0))).1| |(x - (w - ((n : ℤ), 0))).2| = (n : ℤ) →
        max |(y - (w - ((n : ℤ), 0))).1| |(y - (w - ((n : ℤ), 0))).2| = 2 * (n : ℤ) →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
          γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)})
        atTop (𝓝 1) := by
  obtain ⟨t, δ, γ, ht, hδ, hγ, hlow, hheavy⟩ := hP.downwardFiniteEnergy
  refine ⟨t, δ, γ, ht, hδ, hγ, hlow, ?_⟩
  have hinv : IsTranslationInvariant P := hP.ergodic.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hheavy tendsto_const_nhds ?_
    (fun n => prob_le_one)
  intro n
  calc P (PartB.Transfer.heavyEvent t γ n)
      = P (latticeShift (w - ((n : ℤ), 0)) ⁻¹' PartB.Transfer.heavyEvent t γ n) :=
        (translatedHeavy_measure_preimage hinv t γ (w - ((n : ℤ), 0)) n).symm
    _ ≤ _ := measure_mono (translatedHeavy_preimage_subset t γ (w - ((n : ℤ), 0)) n)

end AhlbergHoffman.A2.Prescribed
