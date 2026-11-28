/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.JordanVertex

/-!
# A repeated intersection vertex

The recurrent intersections lie in the union of two
finite defect sublevel sets. A vertex and one of the two sides recur infinitely often.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F131 (hF121 : Stmt.F121) (hF128 : Stmt.F128)
    (hF129 : Stmt.F129) (hF130 : Stmt.F130) : Stmt.F131 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  classical
  have haD : a ∈ slopeSet P :=
    (slopeSet_supports_and_gaps P hP μ hμ).2.1 p hu.1.1 ha
  have har₁ : a ≠ r₁ := fun he => hr₁.2.2 (he ▸ ha)
  have har₂ : a ≠ r₂ := fun he => hr₂.2.2 (he ▸ ha)
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [hF121 P hP hμ hC hu ha hb hr₁ hr₂ hord,
    hF128 P hP hμ hC hu ha hb hr₁ hr₂ hord,
    hac.ae_le (OneCornerCrossingAux.ae_crossMeasure_environment
      ((hF129 P hP hC haD hr₂.1).and ((hF129 P hP hC haD hr₁.1).and
        ((hF130 P hP hC haD hr₂.1 har₂).and (hF130 P hP hC haD hr₁.1 har₁)))))]
      with ξ hrec hmeet hω
  obtain ⟨M, -, N, hN, hN0, hbound⟩ := hrec
  obtain ⟨hd₂, hd₁, hf₂, hf₁⟩ := hω
  let x := xMinus (level C r₁ r₂) ξ 0
  let W₂ := {w : Vertex | w ∈ Set.range (C.G a ξ.ω x) ∧
    (passageTime ξ.ω x w : ℝ) - C.B r₂ ξ.ω x w ≤ 4 * (M : ℝ) + 1}
  let W₁ := {w : Vertex | w ∈ Set.range (C.G a ξ.ω x) ∧
    (passageTime ξ.ω x w : ℝ) - C.B r₁ ξ.ω x w ≤ 4 * (M : ℝ) + 1}
  have hfin : (W₂ ∪ W₁).Finite := (hf₂ x _).union (hf₁ x _)
  have hex : ∀ k : ℕ, ∃ w ∈ W₂ ∪ W₁,
      w ∈ Set.range (leftRay C r₁ r₂ ξ (-(N k : ℤ))) ∨
        w ∈ Set.range (rightRay C r₁ r₂ ξ (-(N k : ℤ))) := by
    intro k
    obtain ⟨w, hw, hs⟩ := hmeet (N k) (hN0.trans (hN.monotone (Nat.zero_le k)))
    rcases hs with hl | hr
    · exact ⟨w, Or.inl ⟨hw, hd₂ x _ w _ hw hl (hbound k).1⟩, Or.inl hl⟩
    · exact ⟨w, Or.inr ⟨hw, hd₁ x _ w _ hw hr (hbound k).2⟩, Or.inr hr⟩
  obtain ⟨w, hw, hfreq⟩ := hfin.frequently_exists.mp (Filter.Frequently.of_forall (f := atTop) hex)
  have hwa : w ∈ Set.range (C.G a ξ.ω x) := hw.elim And.left And.left
  rcases Filter.frequently_or_distrib.mp hfreq with hl | hr
  · exact Or.inl ⟨w, hwa, hN.tendsto_atTop.frequently hl⟩
  · exact Or.inr ⟨w, hwa, hN.tendsto_atTop.frequently hr⟩

end AhlbergHoffman.A2.PartF
