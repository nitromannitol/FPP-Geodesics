/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.Coins
public import AhlbergHoffman.Strict.SI.PathSaving

/-! # Saving probability on each original-input fibre -/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.Strict.SI

theorem conditional_saving (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {aLo bHi : ℝ≥0} (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    {U : Type*} (o : Config × U) (ε : I) (E : Finset Edge)
    {x y : ℤ × ℤ} (path : grid.Walk x y) (hp : path.IsPath)
    (hE : ∀ d ∈ path.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E)
    (t : ℝ) (ht : t ≤ (siHighEdgeCount bHi o.1 path : ℝ)) :
    ENNReal.ofReal (1 - Real.exp (-(ε : ℝ) * t)) ≤
      (siAuxiliaryLaw F aLo ε E)
        {a | (walkCost (siLowered bHi E (o, a)) path : ℝ) ≤
          (walkCost o.1 path : ℝ) - siGap bHi aLo} := by
  let := auxiliary_probability F hL ε E
  let H := eligibleEdges bHi o.1 E path
  let failure := {a : SIAuxiliary E | ∀ e ∈ H, (a e).1 = false}
  have hm : MeasurableSet failure := measurableSet_no_success H
  have hcard : t ≤ (H.card : ℝ) := by rwa [card_eligibleEdges bHi o.1 E hp hE]
  have hfail : (siAuxiliaryLaw F aLo ε E) failure ≤
      ENNReal.ofReal (Real.exp (-(ε : ℝ) * t)) := by
    refine (measure_no_success_le F hL ε H).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonpos_left hcard (neg_nonpos.mpr (unitInterval.nonneg ε))
  have hsuccess : ENNReal.ofReal (1 - Real.exp (-(ε : ℝ) * t)) ≤
      (siAuxiliaryLaw F aLo ε E) failureᶜ := by
    rw [prob_compl_eq_one_sub hm, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left hfail 1
  refine hsuccess.trans (measure_mono_ae ?_)
  filter_upwards [ae_low_samples F hL ε E] with a ha
  intro hs
  have hex : ∃ e ∈ H, (a e).1 = true := by
    by_contra hn
    apply hs
    intro e he
    cases hb : (a e).1 with
    | false => rfl
    | true => exact False.elim (hn ⟨e, he, hb⟩)
  obtain ⟨e, he, hc⟩ := hex
  exact saving_of_success hab o a ha path he hc

end AhlbergHoffman.Strict.SI
