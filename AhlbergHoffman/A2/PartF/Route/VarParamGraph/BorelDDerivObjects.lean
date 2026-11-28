/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDEvent

/-!
# Measurability of `∂_t b_{ρ,t}(e)`, `a_{ρ,t}(x)` and `m_{ρ,z}(t)`

On the open domain `0 < t < 𝔏_ρ` the derivative of every cocycle
coordinate is measurable (clamped extension, difference quotients along rational increments), the
profile is one such coordinate and the shifted speed is a countable sum of nonnegative measurable
functions.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F742 (hF711 : Stmt.F711) (hF739 : Stmt.F739) : Stmt.F742 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm D hD
  obtain ⟨E, hmE, hfE, -, hS, hgood, -, hb⟩ :=
    VarParamGraphAux.exists_marked_dom hF711 hF739 (fun _ => True) P hP hμ hQ hC hJ hO Ms Xint hXm D
      hD (Eventually.of_forall fun _ => trivial)
  have hL := VarParamGraphAux.measurable_length_of_dom hS
    (fun ω hω ρ hρ => (hgood ω hω ρ hρ).1)
  have hd := VarParamGraphAux.measurable_deriv_VDom hL hgood hb
  refine ⟨E, hmE, hfE, ?_, fun e => hd e.1 (edgeHead e), fun x => hd 0 x, fun z => ?_⟩
  · exact VarParamGraphAux.measurableSet_VDom_set hS hL
  · unfold mShift
    exact PartB.CornerFlux.Marked.measurable_tsum_nonneg
      (fun e => (continuous_abs.measurable.comp (hd e.1 (edgeHead e))).const_mul _)
      (fun e a => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))

end AhlbergHoffman.A2.PartF
