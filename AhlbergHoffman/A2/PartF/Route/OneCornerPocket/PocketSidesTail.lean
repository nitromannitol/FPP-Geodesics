/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.PocketSides
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Main

/-!
# The remote canonical tail is outside every pocket

Strict cyclic slope order gives the order of ends.
Distinct slopes imply finite intersections, and the pocket-sides statement identifies the outer side.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F127 (hF122 : Stmt.F122) (hF125 : Stmt.F125) : Stmt.F127 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha _ hr₁ hr₂ hord
  have haD := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hu.1.1 ha
  have hne := PartA.slopeCCW_pairwise_ne hord.1
  have henv : ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω →
      IsCrossing (level C r₁ r₂) ξ → ∀ m : ℤ,
      (Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)) ∩
        Set.range (pocketLine C r₁ r₂ ξ m)).Finite ∧
      ∀ᶠ k : ℕ in atTop, C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) k ∈
        outerVertices C r₁ r₂ ξ m := by
    filter_upwards [hF122 P hP hC hr₁.1 hr₂.1, hF125 P hP hC hr₁.1 hr₂.1,
      PartA.ae_endsCCW_of_slopeCCW P hP (hC a haD).1 (hC r₁ hr₁.1).1
        (hC r₂ hr₂.1).1 hord.1,
      PartA.ae_not_coalesce_of_slopes_ne (hC a haD).1 (hC r₁ hr₁.1).1 hne.1,
      PartA.ae_not_coalesce_of_slopes_ne (hC a haD).1 (hC r₂ hr₂.1).1 hne.2.2,
      (hC r₁ hr₁.1).1.1.2.2.2, (hC r₂ hr₂.1).1.1.2.2.2,
      (hC a haD).1.1.2.1, (hC r₁ hr₁.1).1.1.2.1, (hC r₂ hr₂.1).1.1.2.1,
      ae_isMetricConfig P hP] with ω hl ho hcyc hna hn₂ hco₁ hco₂ hga hg₁ hg₂ hmet
    intro ξ hω hξ m
    subst ω
    let x := xMinus (level C r₁ r₂) ξ 0
    have hc : C.G a ξ.ω x ∈ rays ξ.ω (C.G a ξ.ω x 0) := by
      rw [(hga x).1]
      exact hga x
    have hp : rightRay C r₁ r₂ ξ m ∈ rays ξ.ω (rightRay C r₁ r₂ ξ m 0) := by
      change C.G r₁ ξ.ω _ ∈ rays ξ.ω (C.G r₁ ξ.ω _ 0)
      rw [(hg₁ _).1]
      exact hg₁ _
    have hm : leftRay C r₁ r₂ ξ m ∈ rays ξ.ω (leftRay C r₁ r₂ ξ m 0) := by
      change C.G r₂ ξ.ω _ ∈ rays ξ.ω (C.G r₂ ξ.ω _ 0)
      rw [(hg₂ _).1]
      exact hg₂ _
    have hn₁' : ¬ Coalesce (C.G a ξ.ω x) (rightRay C r₁ r₂ ξ m) := hna x _
    have hn₂' : ¬ Coalesce (C.G a ξ.ω x) (leftRay C r₁ r₂ ξ m) := hn₂ x _
    have hrange : Set.range (pocketLine C r₁ r₂ ξ m) =
        Set.range (rightRay C r₁ r₂ ξ m) ∪ Set.range (leftRay C r₁ r₂ ξ m) := by
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : 0 ≤ k
        · exact Or.inr ⟨k.toNat, (pocketLine_nonneg C r₁ r₂ ξ m hk).symm⟩
        · exact Or.inl ⟨(-k - 1).toNat, (pocketLine_neg C r₁ r₂ ξ m (lt_of_not_ge hk)).symm⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨-(k : ℤ) - 1, by
            rw [pocketLine_neg C r₁ r₂ ξ m (by omega)]
            congr 1
            omega⟩
        · exact ⟨k, by simp [pocketLine]⟩
    constructor
    · rw [hrange, Set.inter_union_distrib_left]
      exact (PartA.finite_range_inter_of_not_coalesce hmet hc hp hn₁').union
        (PartA.finite_range_inter_of_not_coalesce hmet hc hm hn₂')
    · apply ((ho ξ rfl hξ m _ hc hn₁' hn₂').1).2
      have he := (hcyc x).rotate
      have he' := PartB.Ideal.endsCCW_congr_snd (hco₂ x (xMinus (level C r₁ r₂) ξ m)) he
      exact (PartB.Ideal.endsCCW_congr_thd
        (hco₁ x (xPlus (level C r₁ r₂) ξ m)) he'.rotate).rotate.rotate
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  apply hac.ae_le
  filter_upwards [OneCornerCrossingAux.ae_crossMeasure_environment henv,
    OneCornerCrossingAux.ae_mem_crossSet
      (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1)] with ξ he hc
  exact he ξ rfl hc.2

end AhlbergHoffman.A2.PartF
