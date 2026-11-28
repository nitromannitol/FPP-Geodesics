/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

/-!
# Assembly of global coalescence

Intersect the simultaneous full events for left and right anchoring.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

/-- **Global coalescence**: combine the two simultaneous coalescence assertions. -/
theorem Route.F654 (hF652 : Stmt.F652) (hF653 : Stmt.F653) : Stmt.F654 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  filter_upwards [hF652 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF653 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀] with ω hp hm ρ hρ hi
  exact ⟨hp ρ hρ hi, hm ρ hρ hi⟩

end AhlbergHoffman.A2.PartF
