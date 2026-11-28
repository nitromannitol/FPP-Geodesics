/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine.Boundary
public import AhlbergHoffman.A2.PartC.WedgeAux.Sides

/-! # End order determines the side of the boundary line -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

/-- A strict interior end lies on the right side of the line formed by its two boundary rays,
at every vertex off those rays. -/
theorem endsCCW_isRightOf_lineOfRays {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} {v : ℤ × ℤ}
    (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hg : g ∈ rays ω v)
    (hLU : ¬ Coalesce L U) (hsect : EndsCCW L g U)
    {n : ℕ} (hn : g n ∉ Set.range L ∪ Set.range U) :
    Planar.IsRightOf (Planar.lineOfRays L U) (g n) := by
  have hneLU : L ≠ U := by
    intro he
    apply hLU
    subst U
    exact ⟨0, 0, fun k => by simp⟩
  have hneLg : L ≠ g := by
    intro he
    exact hn (Or.inl ⟨n, congrFun he n⟩)
  have hnegU : g ≠ U := by
    intro he
    exact hn (Or.inr ⟨n, congrFun he.symm n⟩)
  have htree := (PartC.endsCCW_iff_treeSBtw hω hL hg hU hneLg hnegU hneLU).mp hsect
  exact (PartC.treeSBtw_iff_isRightOf_lineOfRays hω hL hU hg hneLU hn).mp htree

end AhlbergHoffman.A2.PartB.Late
