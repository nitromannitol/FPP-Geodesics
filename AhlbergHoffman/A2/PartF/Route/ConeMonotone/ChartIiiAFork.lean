/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeMonotone.ChartIiiASides
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides

/-!
# The fork vertex

`Route.F253`: by the statement on the two sides of `Υ` the vertex `y` of the ray
`k = G_{q₁}(y)` is on the right of `Υ = lineOfRays (G_{-ρ_ℓ}(x)) (G_{q₂}(x))` and the tail of `k` is on the left. If `k`
avoided `Υ`, all its vertices would be on the side of `y` (a walk avoiding `Υ` keeps the side), contradicting the tail and
the lattice Jordan separation. So `k` meets `Υ`, and a vertex `k n ∈ Υ` is not on `G_{-ρ_ℓ}(x) ⊂ Q⁻(x, H₀)`,
hence on `G_{q₂}(x)`. It lies in `Q⁺(x, H₀)` and in `Q⁺(y, H₀)`; adding the two cone inequalities gives the height bound.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The fork vertex**: the rays `G_{q₁}(y)` and `G_{q₂}(x)` meet at a high vertex of both upper cones. -/
theorem Route.F253 (hF251 : Stmt.F251) (hF252 : Stmt.F252) (hF238 : Stmt.F238) (hF239 : Stmt.F239) :
    Stmt.F253 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  filter_upwards [ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    NonCoalescenceAux.ae_canon_net hQ hC, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ,
    hF251 P hP hμ hQ hC hJ, hF252 P hP hμ hQ hC hJ] with
    ω hω hrays hnet h238 h239 h251 h252
  intro H₀ hH₀ x y hy hℓ hHx hHy q₁ hq₁ q₂ hq₂ hr
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  have ha : C.G (-J.ρl) ω x ∈ rays ω x := hrays _ hnegl x
  have hb : C.G q₂ ω x ∈ rays ω x := hrays _ hq₂.1 x
  have hk : C.G q₁ ω y ∈ rays ω y := hrays _ hq₁.1 y
  have hA : ∀ m, C.G (-J.ρl) ω x m ∈ Qminus x H₀ :=
    h239 x H₀ hHx _ ha (-J.ρl) (hQ.1 hnegl) (by rw [neg_neg]; exact ⟨hJ.2.2.2.1, Or.inl rfl⟩)
      ((hnet _ hnegl).2 x)
  have hB : ∀ m, C.G q₂ ω x m ∈ Qplus x H₀ :=
    h238 x H₀ hHx _ hb q₂ ⟨hQ.1 hq₂.1, hq₂.2⟩ ((hnet _ hq₂.1).2 x)
  have hK : ∀ m, C.G q₁ ω y m ∈ Qplus y H₀ :=
    h238 y H₀ hHy _ hk q₁ ⟨hQ.1 hq₁.1, hq₁.2⟩ ((hnet _ hq₁.1).2 y)
  obtain ⟨hne, -, -, -⟩ := h251 x H₀ hHx q₂ hq₂
  obtain ⟨hright, hleft, hdis⟩ := h252 H₀ hH₀ x y hy hℓ hHx hHy q₁ hq₁ q₂ hq₂ hr
  have hkp := Glue.isRay_planar hω.1 hk.2
  have hmeet : ∃ n, C.G q₁ ω y n ∈ range (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := eventually_atTop.1 hleft
    have hR : Planar.IsRightOf (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x))
        (C.G q₁ ω y N) := by
      refine (Planar.isRightOf_iff_of_seq hkp.adj (Nat.zero_le N) (fun j _ _ => hcon j)).1 ?_
      rw [hk.1]
      exact hright
    exact PartC.not_isLeftOf_and_isRightOf_lineOfRays hω ha hb hne _ ⟨hN N le_rfl, hR⟩
  obtain ⟨n, hn⟩ := hmeet
  have hnb : C.G q₁ ω y n ∈ range (C.G q₂ ω x) := by
    rcases Planar.range_lineOfRays_subset _ _ hn with ⟨m, hm⟩ | hb'
    · exact absurd (hm ▸ hA m) (Set.disjoint_left.1 hdis ⟨n, rfl⟩)
    · exact hb'
  obtain ⟨m, hm⟩ := hnb
  refine ⟨C.G q₁ ω y n, ⟨n, rfl⟩, ⟨m, hm⟩, hm ▸ hB m, hK n, ?_⟩
  have h1 := hK n
  have h2 : C.G q₁ ω y n ∈ Qplus x H₀ := hm ▸ hB m
  rw [mem_Qplus] at h1 h2
  have hs : sJ = 1 / 3 := rfl
  rw [hs] at h1 h2 ⊢
  have hyr : (y.2 : ℝ) = x.2 := by rw [hy]
  have a1 := le_abs_self (((C.G q₁ ω y n).1 : ℝ) - x.1)
  have a2 := neg_abs_le (((C.G q₁ ω y n).1 : ℝ) - y.1)
  linarith

end AhlbergHoffman.A2.PartF
