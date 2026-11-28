/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.ArmWindows
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Corridors
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Staircase
public import AhlbergHoffman.Strict.MI.MetricGraph.Walks
import Mathlib.Tactic

/-! # The route pieces of the realized corridors and tests

The physical route of a chain is built from three kinds of pieces, all in the template's own
environment `RealizedAccess.environment I o ξ` at the fixed phases `ξ = withPhases I π ω`:
* **staircases** of the corridor grid: on a valid grid their corrected cost is `β` times their
  `segA`, `segB` and `turn` terms (`corrected_stair_realized`, from the recipe's
  `MeetGrid.corrected_staircase`);
* **detours** between a corridor portal and a test road's exterior vertex: a lattice walk, lifted to
  the metric graph (`walkPiece`). When an exterior walk exists, one comes within `ε` of
  `β` times the detour term (`exists_walk_lt_detour`);
* **tests**: when the improvement is positive, a tunnel path comes within `ε` of `−β` times the
  improvement (`exists_testPath_lt`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Walk pieces -/

/-- A lattice walk as a one-piece route. -/
def walkPiece {x y : ℤ × ℤ} (γ : grid.Walk x y) : List RoutePiece :=
  [.walk (MetricGraph.liftWalk γ)]

theorem isRoute_walkPiece {x y : ℤ × ℤ} (γ : grid.Walk x y) {X Y : MetricGraphPoint}
    (hX : MetricGraph.vertex x = X) (hY : MetricGraph.vertex y = Y) :
    IsRoute X (walkPiece γ) Y :=
  ⟨hX, trivial, hY⟩

theorem corrected_walkPiece (h : Plane →L[ℝ] ℝ) (env : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y)
    {X Y : MetricGraphPoint} (hX : MetricGraph.vertex x = X) (hY : MetricGraph.vertex y = Y)
    (gx gy : ℝ) :
    correctedRoute h env (walkPiece γ) X Y gx gy =
      (walkCost env γ : ℝ) - h (toPlane y - toPlane x) - gy + gx := by
  subst hX hY
  simp only [correctedRoute, walkPiece, routeCost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, RoutePiece.cost, MetricGraph.walkCost_liftWalk]
  rfl

/-! ### Detours -/

section Detour

variable (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
  (v : Fin 2 → Fin (Sp : ℕ))

/-- **A nearly optimal detour walk**: when an exterior walk exists, some walk has corrected cost
within `ε` of `β` times the detour term. -/
theorem exists_walk_lt_detour (ξ : I.Ω) {x y : ℤ × ℤ} (gx gy : ℝ)
    (hex : ∃ γ : grid.Walk x y, RealizedAccess.exteriorWalk D I o ty Sp v γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ γ : grid.Walk x y, (walkCost (RealizedAccess.environment I o ξ) γ : ℝ) -
        I.f.h (toPlane y - toPlane x) - gy + gx <
      I.β * RealizedAccess.detour D I o ty Sp v ξ x y gx gy + ε := by
  set T : EReal := ⨅ γ : grid.Walk x y, if RealizedAccess.exteriorWalk D I o ty Sp v γ then
    ((walkCost (RealizedAccess.environment I o ξ) γ : ℝ) - I.f.h (toPlane y - toPlane x) - gy +
      gx : EReal) else ⊤ with hT
  have hcoe : ∀ γ : grid.Walk x y,
      ((walkCost (RealizedAccess.environment I o ξ) γ : ℝ) - I.f.h (toPlane y - toPlane x) - gy +
        gx : EReal) = (((walkCost (RealizedAccess.environment I o ξ) γ : ℝ) -
          I.f.h (toPlane y - toPlane x) - gy + gx : ℝ) : EReal) := fun γ => by
    norm_cast
  have hβ := I.β_pos
  have hdet : I.β * RealizedAccess.detour D I o ty Sp v ξ x y gx gy = T.toReal := by
    unfold RealizedAccess.detour
    rw [← hT]
    field_simp
  obtain ⟨γ₀, hγ₀⟩ := hex
  have htop : T ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top
      ((walkCost (RealizedAccess.environment I o ξ) γ₀ : ℝ) - I.f.h (toPlane y - toPlane x) - gy +
        gx)) ?_
    refine iInf_le_of_le γ₀ ?_
    simp only [hγ₀, ↓reduceIte, hcoe, le_refl]
  have hbot : T ≠ ⊥ := by
    have hle : ((-I.f.h (toPlane y - toPlane x) - gy + gx : ℝ) : EReal) ≤ T := by
      refine le_iInf fun γ => ?_
      by_cases hγ : RealizedAccess.exteriorWalk D I o ty Sp v γ
      · simp only [hγ, ↓reduceIte, hcoe]
        refine EReal.coe_le_coe_iff.2 ?_
        have := (walkCost (RealizedAccess.environment I o ξ) γ).2
        linarith
      · simp only [hγ, ↓reduceIte, le_top]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  have hlt : T < ((T.toReal + ε : ℝ) : EReal) :=
    calc T = ((T.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
      _ < ((T.toReal + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
  rw [hT] at hlt
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hlt
  by_cases hext : RealizedAccess.exteriorWalk D I o ty Sp v γ
  · simp only [hext, ↓reduceIte, hcoe] at hγ
    refine ⟨γ, ?_⟩
    rw [hdet]
    exact EReal.coe_lt_coe_iff.1 hγ
  · simp only [hext, ↓reduceIte] at hγ
    exact absurd hγ (not_lt.2 le_top)

end Detour

/-! ### Staircases -/

section Stair

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The corrected cost of a staircase of the realized corridor grid** is `β` times its terms. -/
theorem corrected_stair_realized (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hv : (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).Valid (withPhases I π ω))
    {a b : ℤ × ℤ} (hab : a ≤ b) :
    correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω))
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).stair (withPhases I π ω) a b)
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω) a)
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω) b)
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge (withPhases I π ω) a)
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge (withPhases I π ω) b) =
      I.β * ∑ e ∈ stairTerms a b, RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π e ω := by
  have hβ := I.β_pos.ne'
  set C := RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v with hC
  have h := (C.toMeetGrid (withPhases I π ω) hv).corrected_staircase
    (fun k => C.gA k (withPhases I π ω)) (fun l => C.gB l (withPhases I π ω)) I.f.h
    (RealizedAccess.environment I o (withPhases I π ω)) (Prod.le_def.1 hab).1 (Prod.le_def.1 hab).2
  change correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω))
      (C.stair (withPhases I π ω) a b) (C.pt (withPhases I π ω) a) (C.pt (withPhases I π ω) b)
      (C.startGauge (withPhases I π ω) a) (C.endGauge (withPhases I π ω) b) = _ at h
  rw [h]
  simp only [stairTerms, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_singleton,
    segAEmb_apply, segBEmb_apply, RealizedAccess.rawTerm]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_div_cancel₀ _ hβ]
  simp only [MeetGrid.segA, MeetGrid.segB, MeetGrid.switch, CorridorGrid.toMeetGrid, ← hC]
  ring

/-! ### Nearly optimal tests -/

/-- **A nearly optimal tunnel path** of a test with positive improvement. -/
theorem exists_testPath_lt (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) (ξ : I.Ω)
    (hu : 0 < RealizedAccess.improvement hPF hp hMoment hμ I o ty z ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : RealizedAccess.TestPath I o ty z ξ,
      centerLabelCost I.f.h (RealizedAccess.environment I o ξ)
          (RealizedAccess.road I o (shiftLabel ty.incoming z) ξ)
          (RealizedAccess.road I o (shiftLabel ty.outgoing z) ξ)
          (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) ξ
            (RealizedAccess.center I o (shiftLabel ty.incoming z) (ty.inCell + siteVec z) ξ))
          (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) ξ
            (RealizedAccess.center I o (shiftLabel ty.outgoing z) (ty.outCell + siteVec z) ξ))
          (RealizedAccess.center I o (shiftLabel ty.incoming z) (ty.inCell + siteVec z) ξ)
          (RealizedAccess.center I o (shiftLabel ty.outgoing z) (ty.outCell + siteVec z) ξ) q <
        -(I.β * RealizedAccess.improvement hPF hp hMoment hμ I o ty z ξ) + ε := by
  set T := RealizedAccess.infimum hPF hp hMoment hμ I o ty z ξ with hT
  have hβ := I.β_pos
  have hdef : RealizedAccess.improvement hPF hp hMoment hμ I o ty z ξ = -T.toReal / I.β := rfl
  have hval : -(I.β * RealizedAccess.improvement hPF hp hMoment hμ I o ty z ξ) = T.toReal := by
    rw [hdef]
    field_simp
  have hneg : T.toReal < 0 := by
    rw [hdef] at hu
    have h := (div_pos_iff_of_pos_right hβ).1 hu
    linarith
  have htop : T ≠ ⊤ := fun h => by
    rw [h, EReal.toReal_top] at hneg
    exact lt_irrefl _ hneg
  have hbot : T ≠ ⊥ := tunnelInfimum_ne_bot _ _ _ _ _ _ _ _ _ _ _ _ _
  have hlt : T < ((T.toReal + ε : ℝ) : EReal) :=
    calc T = ((T.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
      _ < ((T.toReal + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
  rw [hT] at hlt
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 hlt
  exact ⟨q, by rw [hval]; exact EReal.coe_lt_coe_iff.1 hq⟩

end Stair

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical
