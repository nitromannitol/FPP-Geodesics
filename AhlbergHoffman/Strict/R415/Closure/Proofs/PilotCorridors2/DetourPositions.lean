/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourRoutes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.CorridorGrid
public import AhlbergHoffman.Strict.R415.Closure.Defs.Collection
import Mathlib.Tactic

/-! # Positions of the portals and exterior vertices

At fixed phases, where the comparison roads and walls track their nominal lines:
* the corridor meeting of `A`-corridor `k` and `B`-corridor `l` lies within the `±4` windows
  around the nominal intersection, so its cell coordinates are within `4.001` of
  `(index B_l, index A_k)` (`portal_position`);
* the clock-distance exterior vertex of a test road is within `1/30` of the face of the halo box
  moved out by `100(8H+21)` along the road, and within `1/2000` of the road's index across it
  (`exterior_*_position`). The road's origin cancels through its exact center level.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- Tracking of every comparison road at the fixed phases `π` and sample `ω`. -/
def ComparisonTracked (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : Prop :=
  ∀ (k : ℤ) (u : ℝ),
    ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (RealizedAccess.road I o ⟨0, k⟩ (withPhases I π ω)) u -
      ((RealizedAccess.road I o ⟨0, k⟩ (withPhases I π ω)).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o) +
        (k : ℝ) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000

/-- Tracking of every wall at the fixed phases `π` and sample `ω`. -/
def WallTracked (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : Prop :=
  ∀ (j : ℤ) (u : ℝ),
    ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (phasedWall I o π j ω) u -
      ((j : ℝ) • (Deterministic.Slots.slopedFrame (Recipes.Primary.geometry I o)).symm
          (Pi.single 0 1) +
        ((j : ℝ) * Recipes.Primary.slope I + wallFraction I o π j) •
          Roads.directionB (Recipes.Primary.geometry I o) +
        (phasedWall I o π j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000

theorem ae_tracked (I : Run P p S) (hPF : IsIIDWeights P F)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ComparisonTracked I o π ω ∧ WallTracked I o π ω := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  filter_upwards [ae_comparison_tracking I hPF o π, ae_phasedWall_tracking I hPF o h π]
    with ω hA hW
  exact ⟨hA, hW⟩

/-- **The corridor meetings lie in their windows**, at a tracked sample. -/
theorem corridor_meet_clock (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (k l : ℤ) :
    ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4 ≤
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω)).1.2
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω)) ∧
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω)).1.2
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω)) ≤
        ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + 4 := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hs1 : Recipes.Primary.slope I < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hδ : (1 + Recipes.Primary.slope I) * (8 * (Recipes.Primary.slope I / 1000)) ≤ 4 := by
    nlinarith
  have hmeet : ∀ kA jB : ℤ, ∃ a b, P1.windowMeeting ((jB : ℝ) - 4) ((jB : ℝ) + 4)
      ((kA : ℝ) - wallFraction I o π jB - 4) ((kA : ℝ) - wallFraction I o π jB + 4)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω),
        RealizedAccess.road I o ⟨1, jB⟩ (withPhases I π ω)) a b := by
    intro kA jB
    obtain ⟨a, b, hab⟩ := (Deterministic.Slots.spareMeetings_of_sourceTracking
      (Recipes.Primary.geometry I o)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω)) (fun j => phasedWall I o π j ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) (kA : ℝ) hn
      (fun j => (j : ℝ) * Recipes.Primary.slope I + wallFraction I o π j) (hA kA) hW).nonempty jB
    rw [Recipes.Primary.geometry_s_real, abs_of_nonneg hs0] at hab
    refine ⟨a, b, ?_⟩
    rw [road_wall_withPhases]
    exact windowMeeting_mono hab (by linarith) (by linarith) (by linarith) (by linarith)
  have hca : RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) := by
    rw [centerLevel_comparison I o _ rfl]
    ring
  have hcb : RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index := by
    rw [centerLevel_wall I o h _ rfl]
    ring
  have hwin : P1.windowMeeting
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 + 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 + 4)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω),
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω)) := by
    refine meetPair_window _ _ _ _ _ _ ?_
    rw [hca, hcb]
    exact hmeet _ _
  have h1 := hwin.1
  have h2 := hwin.2.1
  constructor <;> linarith

/-- **The cell coordinates of a corridor meeting.** -/
theorem portal_position (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (k l : ℤ) :
    |cellCoord I o (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k
        (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))) 0 -
        (RealizedAccess.corridorLabel Sp v 1 l).index| ≤ 4 + 1 / 2000 ∧
      |cellCoord I o (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k
        (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))) 1 -
        (RealizedAccess.corridorLabel Sp v 0 k).index| ≤ 1 / 2000 := by
  obtain ⟨hc1, hc2⟩ := corridor_meet_clock hPF hp hMoment hμ I hdiv o Sp v π ω hA hW k l
  have hpos := comparison_position I o
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω))
    ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ)
    (hA (RealizedAccess.corridorLabel Sp v 0 k).index)
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))
  obtain ⟨p0, p1⟩ := hpos
  refine ⟨?_, p1⟩
  rw [abs_le] at p0 ⊢
  constructor <;> linarith [p0.1, p0.2]

/-! ### Origins of the test roads -/

theorem meshPoint_comparison_fst (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hl : l.family = 0)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    (Gauges.meshPoint I (RealizedAccess.world o)
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) (withPhases I π ω)))).1 = 0 := by
  have h := centerLevel_comparison I o l hl (0, 0) π ω
  unfold RealizedAccess.centerLevel at h
  simp only [hl, ↓reduceIte] at h
  linarith

theorem meshPoint_wall_snd (I : Run P p S) (o : Fin 2) (hdiv : PhaseArithmetic.phaseDivisor
      I.plan ∣ (I.n : ℕ)) (l : RoadLabel) (hl : l.family = 1)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    (Gauges.meshPoint I (RealizedAccess.world o)
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) (withPhases I π ω)))).2 =
      wallFraction I o π l.index := by
  have h := centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) l hl (0, 0) π ω
  unfold RealizedAccess.centerLevel at h
  have hl' : l.family ≠ 0 := by rw [hl]; decide
  simp only [hl', ↓reduceIte] at h
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
