/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.BasicLine
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.PartE.Route.PocketExit
public import AhlbergHoffman.A2.Surface.Main.SlopeSetSupports

/-!
# A vertex where the corner ray meets the pocket boundary

A lattice ray starting in the closed right pocket
and eventually on the left must meet the line of its two boundary rays.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem range_pocketLine_subset {C : Canon} {r₁ r₂ : Slope} (ξ : State) (m : ℤ) :
    Set.range (pocketLine C r₁ r₂ ξ m) ⊆
      Set.range (leftRay C r₁ r₂ ξ m) ∪ Set.range (rightRay C r₁ r₂ ξ m) := by
  rintro z ⟨k, rfl⟩
  by_cases hk : 0 ≤ k
  · exact Or.inl ⟨k.toNat, (pocketLine_nonneg C r₁ r₂ ξ m hk).symm⟩
  · exact Or.inr ⟨(-k - 1).toNat, (pocketLine_neg C r₁ r₂ ξ m (lt_of_not_ge hk)).symm⟩

end OneCornerPocketAux

theorem Route.F128 (hF122 : Stmt.F122) (hF124 : Stmt.F124)
    (hF127 : Stmt.F127) : Stmt.F128 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  have haD : a ∈ slopeSet P :=
    (slopeSet_supports_and_gaps P hP μ hμ).2.1 p hu.1.1 ha
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [hac.ae_le (OneCornerCrossingAux.ae_mem_crossSet
      (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1)),
    hac.ae_le (OneCornerCrossingAux.ae_crossMeasure_environment
      ((hF122 P hP hC hr₁.1 hr₂.1).and ((hF124 P hP hC hr₁.1 hr₂.1).and
        (((hC a haD).1.1.2.1).and (((hC r₁ hr₁.1).1.1.2.1).and
          (((hC r₂ hr₂.1).1.1.2.1).and (ae_isMetricConfig P hP))))))),
    hF127 P hP hμ hC hu ha hb hr₁ hr₂ hord] with ξ hξ hω hout N hN
  obtain ⟨hlines, hpockets, hga, hg₁, hg₂, hmet⟩ := hω
  have hd := (hlines ξ rfl hξ.2).1
  have hx := ((hpockets ξ rfl hξ.2 (-(N : ℤ)) 0).1 (by omega)).1
  have hc := hga (xMinus (level C r₁ r₂) ξ 0)
  have hcR := Glue.isRay_planar hmet.1 hc.2
  by_contra hn
  have hoff (k : ℕ) : C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) k ∉
      Set.range (pocketLine C r₁ r₂ ξ (-(N : ℤ))) := by
    intro hk
    exact hn ⟨_, ⟨⟨k, rfl⟩, OneCornerPocketAux.range_pocketLine_subset ξ _ hk⟩⟩
  rcases hx with hx | hx
  · have hr (j : ℕ) : Planar.IsRightOf (pocketLine C r₁ r₂ ξ (-(N : ℤ)))
        (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) j) := by
      apply (Planar.isRightOf_iff_of_seq hcR.adj (Nat.zero_le j) (fun k _ _ => hoff k)).mp
      rwa [hc.1]
    obtain ⟨j, hj⟩ := (hout (-(N : ℤ))).2.exists
    have hgp := Glue.isRay_planar hmet.1 (hg₁ (xPlus (level C r₁ r₂) ξ (-(N : ℤ)))).2
    have hgm := Glue.isRay_planar hmet.1 (hg₂ (xMinus (level C r₁ r₂) ξ (-(N : ℤ)))).2
    have hadj : Planar.squareLattice.Adj (rightRay C r₁ r₂ ξ (-(N : ℤ)) 0)
        (leftRay C r₁ r₂ ξ (-(N : ℤ)) 0) := by
      change Planar.squareLattice.Adj (C.G r₁ ξ.ω _ 0) (C.G r₂ ξ.ω _ 0)
      rw [(hg₁ _).1, (hg₂ _).1]
      exact (Separation.adj_corner _ _).symm
    have hb := PartE.not_isLeftOf_and_isRightOf_pocketLineOfRays hgp hgm hadj
      (hd _ _).symm (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) j)
    have hh : Planar.IsLeftOf (pocketLine C r₁ r₂ ξ (-(N : ℤ)))
        (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) j) ∧
        Planar.IsRightOf (pocketLine C r₁ r₂ ξ (-(N : ℤ)))
          (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) j) := ⟨hj, hr j⟩
    rw [OneCornerPocketAux.pocketLine_eq_shifted_line ξ _ (hd _ _).symm,
      PartE.isLeftOf_comp_add_iff, PartE.isRightOf_comp_add_iff] at hh
    exact hb hh
  · exact hoff 0 (by rwa [hc.1])

end AhlbergHoffman.A2.PartF
