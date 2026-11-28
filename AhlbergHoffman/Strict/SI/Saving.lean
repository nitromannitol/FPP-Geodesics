/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.Levels
public import AhlbergHoffman.Strict.SI.Likelihood
public import AhlbergHoffman.Strict.SI.SavingProbability
public import AhlbergHoffman.Strict.SI.ExceptionalEvent
import AhlbergHoffman.Strict.Statements.Percolation.LongPathsHighEdges

/-! # The saving interface

The cutoff and exceptional-event constants are exactly witnesses supplied
by the high-edge-density theorem. No metric or shape input is used.
-/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.Strict.SI

/-- The complete saving interface, with exactly the predicate `si_saving` as conclusion. -/
theorem si_saving_holds (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) : si_saving F := by
  obtain ⟨bHi, hb, hFb, θ, c, C, hθ, hc, hC, hbound⟩ :=
    measure_longPaths_fewHigh_le F hAtom
  refine ⟨bHi, hb, hFb, θ, c, C, hθ, hc, hC, ?_⟩
  intro aLo ha
  obtain ⟨hL, _, _, hgap⟩ := si_levels_holds F bHi hb hFb aLo ha
  have hab := low_level_lt hb ha
  have hmass : F (Iic aLo) ≠ 0 := by
    intro hzero
    simp only [siLowMass, hzero, ENNReal.toReal_zero, lt_self_iff_false] at hL
  refine ⟨hL, hgap, ?_⟩
  intro P _ hPF
  refine ⟨si_output_likelihood_holds P F hPF hab hL, ?_⟩
  intro U _ ν _ S C_V n m H ε hm hH hn hε hcard
  dsimp only
  have hfailure : MeasurableSet {o : Config × U | o.1 ∈ siFewHighEvent bHi θ S m} :=
    (measurableSet_fewHighEvent bHi θ S m).preimage measurable_fst
  refine ⟨hfailure, ?_, ?_, ae_walkCost_le P ν F hab hmass ε (siRegionEdges S)⟩
  · have hevent : (P.prod ν) {o : Config × U | o.1 ∈ siFewHighEvent bHi θ S m} =
        P (siFewHighEvent bHi θ S m) :=
      measurePreserving_fst.measure_preimage
        (measurableSet_fewHighEvent bHi θ S m).nullMeasurableSet
    rw [hevent]
    refine (hbound P hPF S m hm).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * S.card * Real.exp (-c * m)
        ≤ C * (C_V * (n : ℝ) ^ 2) * Real.exp (-c * m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le)
            (Real.exp_pos _).le
      _ = C * C_V * (n : ℝ) ^ 2 * Real.exp (-c * m) := by ring
  · intro ρ hρ o ho
    obtain ⟨hp, hlen, hE⟩ := hρ.2 o
    have hcount := high_count_le_of_not_failure hθ hm ho (ρ o).walk hp hlen hE
    refine ⟨hcount, ?_⟩
    have hsave := conditional_saving F hab hmass o ε (siRegionEdges S)
      (ρ o).walk hp hE (θ * m) hcount
    have hexp : -(ε : ℝ) * (θ * m) = -θ * m * H / n := by rw [hε]; ring
    rwa [hexp] at hsave

end AhlbergHoffman.Strict.SI
