/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour

/-!
# Conditional redraw on a full event

Intersecting the landing event with a full event does not
change its conditional expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

theorem Route.F415 : Stmt.F415 := by
  intro P _ t₀ δ₀ γ hc Ωm hΩm h1 e
  have hfull : ∀ᵐ ω ∂P, ω ∈ Ωm := (mem_ae_iff_prob_eq_one hΩm).2 h1
  have heq : P[(Ωm ∩ {ω' : Config | (ω' e : ℝ) < t₀ - δ₀}).indicator
      (fun _ => (1 : ℝ)) | otherEdges e] =ᵐ[P]
      P[({ω' : Config | (ω' e : ℝ) < t₀ - δ₀}).indicator
      (fun _ => (1 : ℝ)) | otherEdges e] := by
    apply condExp_congr_ae
    filter_upwards [hfull] with ω hω
    simp [Set.indicator, hω]
  filter_upwards [hc.2.2.2.1 e, heq] with ω hω he
  exact he.symm ▸ hω

end AhlbergHoffman.A2.PartF
