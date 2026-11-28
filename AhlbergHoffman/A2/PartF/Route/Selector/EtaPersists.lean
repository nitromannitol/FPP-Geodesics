/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.SingleEdge
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess

/-!
# Recovery of the slope from an avoiding prefix

The cylinder minimum lies between the two
extreme rays of label `ρ`, and therefore has label `ρ` by the characterization of labels.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F607 (hF606 : Stmt.F606) (hF604 : Stmt.F604)
    (hF220 : Stmt.F220) (hF617 : Stmt.F617) : Stmt.F607 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF606 P hP hμ hQ hC hJ hO, hF604 P hP hμ hQ hC hJ hO,
    hF220 P hP hμ hQ hC hJ hO, hF617 P hP hμ hQ hC hJ hO]
    with ω hrange hstar hext hint
  intro w p ρ hρ hp hprefix hpp hpl hps
  have hm := (hext ρ hρ w).2.1
  have hmc : O.Gm ρ ω w ∈ PartD.cyl ω w p := by
    rw [← hprefix]
    exact PartD.mem_cyl_pathPrefix hm.1 p.length
  obtain ⟨σ, _, hs, _⟩ := hstar w p hp hps ⟨_, hmc⟩
  obtain ⟨g, hg, _⟩ := hs.2.2.2
  have hlo := (hrange w p ρ hρ hprefix hpp hpl g hg.1).1.endsLE
  have hhi := hg.2 _ hmc
  have hlabel : g ∈ labelRays ω w ρ := by
    rw [hint ρ hρ.1 hρ.2 w]
    exact ⟨hg.1.1, hlo, hhi⟩
  exact ⟨hp, hps, ⟨_, hmc⟩, g, hg, hlabel.2⟩

end AhlbergHoffman.A2.PartF
