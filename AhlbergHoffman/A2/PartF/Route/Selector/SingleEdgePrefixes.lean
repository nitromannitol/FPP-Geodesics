/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.AccumLabels
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Extremes
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicGeometry

/-! # Prefixes avoiding the three cut rays -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace SelectorAux

theorem exists_prefix_ne {g h : Ray} (h0 : g 0 = h 0) (hne : g ≠ h) :
    ∃ M : ℕ, ∀ m, M ≤ m → PartD.pathPrefix g m ≠ PartD.pathPrefix h m := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk0 : k ≠ 0 := by rintro rfl; exact hk h0
  refine ⟨k, fun m hm he => hk ?_⟩
  have hi : k - 1 < m := by omega
  have heq := congrArg (fun p : List Vertex => p[k - 1]?) he
  simpa [PartD.pathPrefix, List.getElem?_eq_getElem, hi, Nat.sub_add_cancel (by omega : 1 ≤ k)] using heq

end SelectorAux

theorem Route.F608 (hF220 : Stmt.F220) (hF208 : Stmt.F208) : Stmt.F608 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  obtain ⟨hs, hsep⟩ := hF208 P hP hμ hQ hJ.isChartArc
  have hcs := (hC J.rStar (hQ.1 hs)).1
  have hout := (OneSidedLimitsAux.reference_outside_chart
    (PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hcs) hsep).1
  filter_upwards [hF220 P hP hμ hQ hC hJ hO,
    NonCoalescenceAux.ae_canon_net hQ hC, hcs.1.2.1,
    (hC J.ρl (hQ.1 hJ.1)).1.1.2.1] with ω hext hnet hstar hl
  intro w ρ hρ hne
  have hm := (hext ρ hρ w).2.1
  have hρarc : ρ ∈ J.arc μ := ⟨hρ.2.1, Or.inr (Or.inr hρ.2.2)⟩
  have hρl : ρ ≠ J.ρl := (PartA.slopeCCW_pairwise_ne hρ.2.2).2.1
  have hρs : ρ ≠ J.rStar := fun he => hout (he ▸ hρarc)
  have hnL : O.Gm ρ ω w ≠ C.G J.ρl ω w := by
    intro he
    exact hρl (PartA.busemannLinearTo_unique (he ▸ hm.2) ((hnet _ hJ.1).2 w))
  have hnS : O.Gm ρ ω w ≠ C.G J.rStar ω w := by
    intro he
    exact hρs (PartA.busemannLinearTo_unique (he ▸ hm.2) ((hnet _ hs).2 w))
  obtain ⟨a, ha⟩ := SelectorAux.exists_prefix_ne
    (hm.1.1.trans (hext ρ hρ w).1.1.1.1.symm) hne.symm
  obtain ⟨b, hb⟩ := SelectorAux.exists_prefix_ne (hm.1.1.trans (hl w).1.symm) hnL
  obtain ⟨c, hc⟩ := SelectorAux.exists_prefix_ne (hm.1.1.trans (hstar w).1.symm) hnS
  exact ⟨max a (max b c), fun m hm _ =>
    ⟨ha m ((le_max_left _ _).trans hm),
      hb m ((le_max_left b c).trans ((le_max_right _ _).trans hm)),
      hc m ((le_max_right b c).trans ((le_max_right _ _).trans hm))⟩⟩

end AhlbergHoffman.A2.PartF
