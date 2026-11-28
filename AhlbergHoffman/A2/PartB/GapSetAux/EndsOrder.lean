/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Monotonicity of rooted end intervals
-/

@[expose] public section

open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB

/-- Nested counterclockwise intervals with a common first end give the corresponding larger interval. -/
theorem endsCCW_interval_mono {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {L g H U : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hg : g ∈ rays ω x) (hH : H ∈ rays ω x) (hU : U ∈ rays ω x)
    (hinner : EndsCCW L g H) (houter : EndsCCW L H U) : EndsCCW L g U := by
  let := LinearOrder.toCircularOrder (Lex (ℕ → Fin 4))
  have ⟨hLG, hGH, hLH⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hinner
  have ⟨_, hHU, hLU⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne houter
  have htInner := (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω hL hg hH hLG hGH hLH).1 hinner
  have htOuter := (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω hL hH hU hLH hHU hLU).1 houter
  have hsInner := (AhlbergHoffman.Planar.treeSBtw_iff_sbtw L g H).1 htInner
  have hsOuter := (AhlbergHoffman.Planar.treeSBtw_iff_sbtw L H U).1 htOuter
  have hs := sbtw_trans_right hsInner hsOuter
  have hGU : g ≠ U := by
    intro he
    subst U
    exact sbtw_irrefl_right hs
  exact (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω hL hg hU hLG hGU hLU).2
    ((AhlbergHoffman.Planar.treeSBtw_iff_sbtw L g U).2 hs)

end AhlbergHoffman.A2.PartB
