/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.HFacePositions
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CorridorTerms
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourIntegrable
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor

/-! # Integrability of the entry and exit terms at the h-face exterior

The entry (exit) term is the exterior detour value between a corridor portal and the h-face exterior
vertex of the test road, with the corridor gauge at the portal and the test road's gauge at the
exterior vertex. As for the clock-distance exterior, on the tracking event
(`ae_tracked`) the portal and the exterior vertex lie in fixed finite vertex boxes and the exterior
clock is bounded (`entry_position`, `exit_position`). So both gauges are integrable
(`integrable_gauge_template`, `integrable_gA`, `integrable_gB`) and the detour value is dominated
by finitely many fixed exterior walk costs (`integrable_detour`). The exterior parameter is
measurable (`measurable_exterior`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotAccess Closure.Proofs.PilotCorridors
  Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The nominal exterior clock is measurable at fixed phases. -/
theorem measurable_exteriorClock (D : AccessDesign) (I : Run P p S) (o : Fin 2) (l : RoadLabel)
    (base sign : ℝ) (z : Site) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Measurable (fun ω => exteriorClock D I o l base sign z (withPhases I π ω)) := by
  have hl : Measurable (fun ω => Gauges.meshPoint I (RealizedAccess.world o)
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) (withPhases I π ω)))) :=
    (PilotPrimary.measurable_of_displacement I _
      (fun d => Gauges.meshPoint I (RealizedAccess.world o) (toPlane d))).comp
      (measurable_withPhases I π)
  unfold exteriorClock
  by_cases hf : l.family = 0
  · simp only [hf, ↓reduceIte]
    exact ((measurable_const.sub ((measurable_snd.comp hl).mul_const _)).div_const _).sub
      (measurable_fst.comp hl)
  · simp only [hf, ↓reduceIte]
    exact ((measurable_const.sub ((measurable_fst.comp hl).mul_const _)).div_const _).sub
      (measurable_snd.comp hl)

/-- The h-face exterior parameter is measurable at fixed phases. -/
theorem measurable_exterior (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (b : Bool) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Measurable (fun ω => RealizedAccess.exterior D I o ty z b (withPhases I π ω)) := by
  cases b
  · have e : (fun ω => RealizedAccess.exterior D I o ty z false (withPhases I π ω)) = fun ω =>
        ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω))
          (exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z
            (withPhases I π ω))⌋ :=
      funext fun ω => exterior_false_eq D I o ty z _
    rw [e]
    exact Int.measurable_floor.comp (P1.measurable_cutParameter.comp
      ((measurable_road_template I π o _).prodMk (measurable_exteriorClock D I o _ _ _ z π)))
  · have e : (fun ω => RealizedAccess.exterior D I o ty z true (withPhases I π ω)) = fun ω =>
        ⌈cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω))
          (exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z
            (withPhases I π ω))⌉ :=
      funext fun ω => exterior_true_eq D I o ty z _
    rw [e]
    exact Int.measurable_ceil.comp (P1.measurable_cutParameter.comp
      ((measurable_road_template I π o _).prodMk (measurable_exteriorClock D I o _ _ _ z π)))

section Terms

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The entry and exit terms of a source type are integrable**, at the h-face exterior. -/
theorem integrable_detour_terms_hface (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    (D : AccessDesign) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (w : Site) :
    Integrable (RealizedAccess.rawTerm hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i)
        Sp v π (CorridorTerm.entry w)) (I.Q F) ∧
      Integrable (RealizedAccess.rawTerm hPF hp hMoment hμ D I o
        (Closure.sourceType I.plan.g o Q i) Sp v π (CorridorTerm.exit w)) (I.Q F) := by
  have hF := Strict.MI.integrable_weight_of_moment hp hMoment
  have htr := ae_tracked I hPF hdiv o π
  set ty := Closure.sourceType I.plan.g o Q i with hty
  set z := sparseSite Sp v w with hz
  have a1 := abs_nonneg ((siteVec z).1 : ℝ)
  have a2 := abs_nonneg ((siteVec z).2 : ℝ)
  have b1 := le_abs_self ((siteVec z).1 : ℝ)
  have b2 := le_abs_self ((siteVec z).2 : ℝ)
  have c1 := neg_abs_le ((siteVec z).1 : ℝ)
  have c2 := neg_abs_le ((siteVec z).2 : ℝ)
  set Cy : ℝ := |((siteVec z).1 : ℝ)| + |((siteVec z).2 : ℝ)| + armM D I o Q with hCy
  set Cc : ℝ := |((siteVec z).1 : ℝ)| + |((siteVec z).2 : ℝ)| + armM D I o Q + 2 with hCc
  constructor
  · -- the entry term
    have hx : Measurable (fun ω =>
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (portalSW w).1
          (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (portalSW w).1 (portalSW w).2
          (withPhases I π ω))) :=
      Roads.measurable_walkVertex (measurable_subtype_coe.comp (measurable_road_template I π o _))
        (measurable_fst.comp (measurable_corridorMeet I o Sp v π _ _))
    have hy : Measurable (fun ω =>
        (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)).1.1
        (RealizedAccess.exterior D I o ty z false (withPhases I π ω))) :=
      Roads.measurable_walkVertex (measurable_subtype_coe.comp (measurable_road_template I π o _))
        (measurable_exterior D I o ty _ false π)
    set Cx : ℝ := |((RealizedAccess.corridorLabel Sp v 1 (portalSW w).2).index : ℝ)| +
      |((RealizedAccess.corridorLabel Sp v 0 (portalSW w).1).index : ℝ)| + 5 with hCx
    have hV : ∀ᵐ ω ∂I.Q F, (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A
          (portalSW w).1 (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (portalSW w).1 (portalSW w).2
          (withPhases I π ω)),
        (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)).1.1
        (RealizedAccess.exterior D I o ty z false (withPhases I π ω))) ∈
        Calibration.vertexBox ⌈(I.n : ℝ) * ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
          Cx⌉₊ ×ˢ Calibration.vertexBox ⌈(I.n : ℝ) *
            ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * Cy⌉₊ := by
      filter_upwards [htr] with ω ⟨hA, hW⟩
      obtain ⟨hP0, hP1⟩ := portal_position hPF hp hMoment hμ I hdiv o Sp v π ω hA hW
        (portalSW w).1 (portalSW w).2
      obtain ⟨-, hX0, hX1, -⟩ := entry_position D I hdiv hfine o Q i z π ω hA hW
      have e1 := abs_nonneg ((RealizedAccess.corridorLabel Sp v 1 (portalSW w).2).index : ℝ)
      have e2 := abs_nonneg ((RealizedAccess.corridorLabel Sp v 0 (portalSW w).1).index : ℝ)
      rw [Finset.mem_product]
      refine ⟨mem_vertexBox_of_cellCoord I o _ ?_ ?_, mem_vertexBox_of_cellCoord I o _ ?_ ?_⟩
      · rw [abs_le] at hP0 ⊢
        have := le_abs_self ((RealizedAccess.corridorLabel Sp v 1 (portalSW w).2).index : ℝ)
        have := neg_abs_le ((RealizedAccess.corridorLabel Sp v 1 (portalSW w).2).index : ℝ)
        constructor <;> linarith
      · rw [abs_le] at hP1 ⊢
        have := le_abs_self ((RealizedAccess.corridorLabel Sp v 0 (portalSW w).1).index : ℝ)
        have := neg_abs_le ((RealizedAccess.corridorLabel Sp v 0 (portalSW w).1).index : ℝ)
        constructor <;> linarith
      · rw [abs_le] at hX0 ⊢
        simp only [entryVertex] at hX0
        constructor <;> linarith
      · rw [abs_le] at hX1 ⊢
        simp only [entryVertex] at hX1
        constructor <;> linarith
    have hgx := integrable_gB hPF hp hMoment hμ I hfine o Sp v π (portalSW w).1 (portalSW w).2
    have hcb : ∀ᵐ ω ∂I.Q F,
        |(RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)).1.2
          ((RealizedAccess.exterior D I o ty z false (withPhases I π ω) : ℤ) : ℝ)| ≤
          (⌈Cc⌉₊ : ℝ) := by
      filter_upwards [htr] with ω ⟨hA, hW⟩
      exact (entry_position D I hdiv hfine o Q i z π ω hA hW).2.2.2.trans (Nat.le_ceil _)
    have hgy := integrable_gauge_template hPF hp hMoment hμ I o π (shiftLabel ty.incoming z)
      ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
        (measurable_exterior D I o ty _ false π)) ⌈Cc⌉₊ hcb
    exact integrable_detour hPF hF I o D ty Sp v π _ _ hx hy _ hV _ _ hgx hgy
  · -- the exit term
    have hx : Measurable (fun ω =>
        (RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)).1.1
        (RealizedAccess.exterior D I o ty z true (withPhases I π ω))) :=
      Roads.measurable_walkVertex (measurable_subtype_coe.comp (measurable_road_template I π o _))
        (measurable_exterior D I o ty _ true π)
    have hy : Measurable (fun ω =>
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (portalNE w).1
          (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (portalNE w).1 (portalNE w).2
          (withPhases I π ω))) :=
      Roads.measurable_walkVertex (measurable_subtype_coe.comp (measurable_road_template I π o _))
        (measurable_fst.comp (measurable_corridorMeet I o Sp v π _ _))
    set Cx : ℝ := |((RealizedAccess.corridorLabel Sp v 1 (portalNE w).2).index : ℝ)| +
      |((RealizedAccess.corridorLabel Sp v 0 (portalNE w).1).index : ℝ)| + 5 with hCx
    have hV : ∀ᵐ ω ∂I.Q F,
        ((RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)).1.1
          (RealizedAccess.exterior D I o ty z true (withPhases I π ω)),
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (portalNE w).1
          (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (portalNE w).1 (portalNE w).2
          (withPhases I π ω))) ∈
        Calibration.vertexBox ⌈(I.n : ℝ) * ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
          Cy⌉₊ ×ˢ Calibration.vertexBox ⌈(I.n : ℝ) *
            ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * Cx⌉₊ := by
      filter_upwards [htr] with ω ⟨hA, hW⟩
      obtain ⟨hP0, hP1⟩ := portal_position hPF hp hMoment hμ I hdiv o Sp v π ω hA hW
        (portalNE w).1 (portalNE w).2
      obtain ⟨-, hX0, hX1, -⟩ := exit_position D I hdiv hfine o Q i z π ω hA hW
      have e1 := abs_nonneg ((RealizedAccess.corridorLabel Sp v 1 (portalNE w).2).index : ℝ)
      have e2 := abs_nonneg ((RealizedAccess.corridorLabel Sp v 0 (portalNE w).1).index : ℝ)
      rw [Finset.mem_product]
      refine ⟨mem_vertexBox_of_cellCoord I o _ ?_ ?_, mem_vertexBox_of_cellCoord I o _ ?_ ?_⟩
      · rw [abs_le] at hX0 ⊢
        simp only [exitVertex] at hX0
        constructor <;> linarith
      · rw [abs_le] at hX1 ⊢
        simp only [exitVertex] at hX1
        constructor <;> linarith
      · rw [abs_le] at hP0 ⊢
        have := le_abs_self ((RealizedAccess.corridorLabel Sp v 1 (portalNE w).2).index : ℝ)
        have := neg_abs_le ((RealizedAccess.corridorLabel Sp v 1 (portalNE w).2).index : ℝ)
        constructor <;> linarith
      · rw [abs_le] at hP1 ⊢
        have := le_abs_self ((RealizedAccess.corridorLabel Sp v 0 (portalNE w).1).index : ℝ)
        have := neg_abs_le ((RealizedAccess.corridorLabel Sp v 0 (portalNE w).1).index : ℝ)
        constructor <;> linarith
    have hgy := integrable_gA hPF hp hMoment hμ I hfine o Sp v π (portalNE w).1 (portalNE w).2
    have hcb : ∀ᵐ ω ∂I.Q F,
        |(RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)).1.2
          ((RealizedAccess.exterior D I o ty z true (withPhases I π ω) : ℤ) : ℝ)| ≤
          (⌈Cc⌉₊ : ℝ) := by
      filter_upwards [htr] with ω ⟨hA, hW⟩
      exact (exit_position D I hdiv hfine o Q i z π ω hA hW).2.2.2.trans (Nat.le_ceil _)
    have hgx := integrable_gauge_template hPF hp hMoment hμ I o π (shiftLabel ty.outgoing z)
      ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
        (measurable_exterior D I o ty _ true π)) ⌈Cc⌉₊ hcb
    exact integrable_detour hPF hF I o D ty Sp v π _ _ hx hy _ hV _ _ hgx hgy

end Terms

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
