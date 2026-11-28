/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.JordanVertex

/-!
# The two recurrent corner bounds

The level at each high endpoint lies between
`s` and `s + 2M`. Cocycle additivity and domination then give both bounds `4M + 1`.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem level_sub_eq_cocycle {C : Canon} {r₁ r₂ : Slope} {ω : Config}
    (h₁ : ∀ x y z, C.B r₁ ω x z = C.B r₁ ω x y + C.B r₁ ω y z)
    (h₂ : ∀ x y z, C.B r₂ ω x z = C.B r₂ ω x y + C.B r₂ ω y z)
    (x y : Vertex) : level C r₁ r₂ ω y - level C r₁ r₂ ω x =
      C.B r₂ ω x y - C.B r₁ ω x y := by
  unfold level
  rw [h₁ 0 x y, h₂ 0 x y]
  ring

theorem level_high_bounds {C : Canon} {r₁ r₂ : Slope} {ξ : State}
    (hξ : IsCrossing (level C r₁ r₂) ξ)
    (h₁ : ∀ x y z, C.B r₁ ξ.ω x z = C.B r₁ ξ.ω x y + C.B r₁ ξ.ω y z)
    (h₂ : ∀ x y z, C.B r₂ ξ.ω x z = C.B r₂ ξ.ω x y + C.B r₂ ξ.ω y z)
    (hd₁ : ∀ x y, |C.B r₁ ξ.ω x y| ≤ (passageTime ξ.ω x y : ℝ))
    (hd₂ : ∀ x y, |C.B r₂ ξ.ω x y| ≤ (passageTime ξ.ω x y : ℝ))
    (m : ℤ) {M : ℝ}
    (hM : (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ m)
      (xPlus (level C r₁ r₂) ξ m) : ℝ) ≤ M) :
    0 ≤ level C r₁ r₂ ξ.ω (xMinus (level C r₁ r₂) ξ m) - ξ.s ∧
      level C r₁ r₂ ξ.ω (xMinus (level C r₁ r₂) ξ m) - ξ.s ≤ 2 * M := by
  have hc := OneCornerCrossingAux.at_structure hξ m
  have hh := hc.1.2.1
  have hl := hc.1.2.2
  change (crossAt (level C r₁ r₂) ξ m).s <
    level C r₁ r₂ (crossAt (level C r₁ r₂) ξ m).ω (xMinus (level C r₁ r₂) ξ m) at hh
  change level C r₁ r₂ (crossAt (level C r₁ r₂) ξ m).ω (xPlus (level C r₁ r₂) ξ m) <
    (crossAt (level C r₁ r₂) ξ m).s at hl
  rw [hc.2.1, hc.2.2] at hh hl
  have he := level_sub_eq_cocycle h₁ h₂
    (xMinus (level C r₁ r₂) ξ m) (xPlus (level C r₁ r₂) ξ m)
  have hd1 := abs_le.mp (hd₁ (xMinus (level C r₁ r₂) ξ m) (xPlus (level C r₁ r₂) ξ m))
  have hd2 := abs_le.mp (hd₂ (xMinus (level C r₁ r₂) ξ m) (xPlus (level C r₁ r₂) ξ m))
  constructor <;> linarith only [hh, hl, he, hd1.1, hd1.2, hd2.1, hd2.2, hM]

end OneCornerPocketAux

theorem Route.F121 (hF101 : Stmt.F101) (hF120 : Stmt.F120) : Stmt.F121 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  have haD : a ∈ slopeSet P :=
    (slopeSet_supports_and_gaps P hP μ hμ).2.1 p hu.1.1 ha
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [hF120 P hP hμ hC hu ha hb hr₁ hr₂ hord,
    hac.ae_le (OneCornerCrossingAux.ae_mem_crossSet
      (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1)),
    hac.ae_le (OneCornerCrossingAux.ae_crossMeasure_environment
      ((hF101 P hP hC haD).and ((hF101 P hP hC hr₁.1).and (hF101 P hP hC hr₂.1))))]
    with ξ hrec hξ hω
  obtain ⟨M, hM, N, hN, hN0, hbound⟩ := hrec
  obtain ⟨haω, h₁, h₂⟩ := hω
  refine ⟨M, hM, N, hN, hN0, fun k => ?_⟩
  obtain ⟨ht0, htn, hd⟩ := hbound k
  have h0 := OneCornerPocketAux.level_high_bounds hξ.2 h₁.1 h₂.1 h₁.2.1 h₂.2.1 0 ht0
  have hn := OneCornerPocketAux.level_high_bounds hξ.2 h₁.1 h₂.1 h₁.2.1 h₂.2.1 (-(N k : ℤ)) htn
  have he := OneCornerPocketAux.level_sub_eq_cocycle h₁.1 h₂.1
    (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))
  have hcA := haω.1 (xMinus (level C r₁ r₂) ξ 0)
    (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ)))
  have hc₁ := h₁.1 (xMinus (level C r₁ r₂) ξ 0)
    (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ)))
  have hda := abs_le.mp (haω.2.1 (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))
    (xPlus (level C r₁ r₂) ξ (-(N k : ℤ))))
  have hd₁ := abs_le.mp (h₁.2.1 (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))
    (xPlus (level C r₁ r₂) ξ (-(N k : ℤ))))
  have hd' := abs_lt.mp hd
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  constructor
  · linarith only [hd, hM0]
  · apply abs_le.mpr
    constructor <;> linarith only [h0.1, h0.2, hn.1, hn.2, he, hcA, hc₁,
      hda.1, hda.2, hd₁.1, hd₁.2, hd'.1, hd'.2, htn]

end AhlbergHoffman.A2.PartF
