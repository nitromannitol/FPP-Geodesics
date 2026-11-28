/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction

/-!
# The domain of the bigeodesic slope sets

Membership in the realized
slope set supplies exactly the forward linearity hypothesis of the slope-label lemma.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

theorem Route.F203 (hF138 : Stmt.F138) : Stmt.F203 := by
  intro P _ hP μ hμ Q hQ
  filter_upwards [hF138 P hP hμ hQ] with ω hω
  intro x ρ hρ
  obtain ⟨q, hqi, hq, _, hlin⟩ := hρ
  exact (hω q hqi hq ρ hlin).1

end AhlbergHoffman.A2.PartF
