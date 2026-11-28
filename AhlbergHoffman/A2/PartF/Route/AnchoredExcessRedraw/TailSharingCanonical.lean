/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditGood

/-!
# Canonical tails under lowering

The canonical tail statement follows from finite-edit invariance, simultaneously for
the countable slope net. The finite-edit theorem proves the tail and slope
arguments using fixed-slope uniqueness.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

theorem Route.F634 : Stmt.F634 := by
  intro P _ hP μ _ Q hQ C hC J _ O _
  classical
  have : Countable Q := hQ.2.1.to_subtype
  have hsets (r : Q) := PartD.exists_finite_edit_good_set P hP (hC r (hQ.1 r.property)).1
  choose E hE hEP hgood hedit using hsets
  let Ω : Set Config := ⋂ r : Q, E r
  have hΩ : MeasurableSet Ω := MeasurableSet.iInter hE
  have hfull : ∀ᵐ ω ∂P, ω ∈ Ω := by
    simpa only [Ω, mem_iInter] using (ae_all_iff.mpr hEP)
  refine ⟨Ω, hΩ, (mem_ae_iff_prob_eq_one hΩ).1 hfull, ?_⟩
  intro ω hω ω' hω' e s heq _ r hr x
  have hωr := mem_iInter.mp hω (⟨r, hr⟩ : Q)
  have hω'r := mem_iInter.mp hω' (⟨r, hr⟩ : Q)
  exact hedit ⟨r, hr⟩ ω' hω'r ω hωr {e} (fun f hf => by
    rw [heq, PartD.fusLow_lowerEdge_eq, Function.update_of_ne (by simpa only [Finset.mem_singleton] using hf)]) x x

end AhlbergHoffman.A2.PartF
