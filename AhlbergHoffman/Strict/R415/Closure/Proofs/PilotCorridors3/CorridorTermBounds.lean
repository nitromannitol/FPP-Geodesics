/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.EnvelopeChain
import Mathlib.Tactic

/-! # Pathwise envelope bounds of the segment and turn terms

On the tracking event of a fixed phase template, every corridor meeting lies in its `±4` windows
(`corridor_meet_window`). A segment term is the corrected cost of a corridor between two consecutive
meetings, whose clocks lie in a deterministic interval of length `Sp + 9`; by the unit-window chain it
is at most the sum of the envelopes of `Sp + 9` deterministic cells, divided by `β`
(`segA_le`, `segB_le`). A turn term is a gauge difference at a meeting, at most the envelope of the
meeting's cell (`turn_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem mem_nearLabels_of (R : ℕ) (l : RoadLabel) (c : ℤ × ℤ)
    (h : (if l.family = 0 then c.2 else c.1) = l.index) : l ∈ nearLabels R c := by
  refine Finset.mem_image.2 ⟨(l.family, 0), ?_, ?_⟩
  · simp
  · simp only [add_zero, h]

/-- The cell of a comparison road at clock `T`. -/
def cellComp (l : RoadLabel) (T : ℝ) : ℤ × ℤ := (⌊T⌋, l.index)

/-- The cell of a wall at clock `T`, with phase fraction `φ`. -/
def cellWall (l : RoadLabel) (φ T : ℝ) : ℤ × ℤ := (l.index, ⌊T + φ⌋)

theorem cellComp_spec (D : AccessDesign) (I : Run P p S) (o : Fin 2) (l : RoadLabel)
    (hf : l.family = 0) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω) (T : ℝ) :
    l ∈ nearLabels D.labelRadius (cellComp l T) ∧
      |T - RealizedAccess.centerLevel I o l (cellComp l T) (withPhases I π x)| ≤ 1 / 2 := by
  refine ⟨mem_nearLabels_of _ _ _ (by simp only [cellComp, hf, ↓reduceIte]), ?_⟩
  rw [PilotCorridors.centerLevel_comparison I o l hf _ π x]
  simp only [cellComp]
  have h1 := Int.floor_le T
  have h2 := Int.lt_floor_add_one T
  rw [abs_le]
  constructor <;> linarith

theorem cellWall_spec (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (l : RoadLabel)
    (hf : l.family = 1) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω) (T : ℝ) :
    l ∈ nearLabels D.labelRadius (cellWall l (PilotCorridors.wallFraction I o π l.index) T) ∧
      |T - RealizedAccess.centerLevel I o l (cellWall l (PilotCorridors.wallFraction I o π l.index) T)
        (withPhases I π x)| ≤ 1 / 2 := by
  have hf0 : l.family ≠ 0 := by rw [hf]; decide
  refine ⟨mem_nearLabels_of _ _ _ (by simp only [cellWall, hf0, ↓reduceIte]), ?_⟩
  rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) l hf _ π x]
  simp only [cellWall]
  have h1 := Int.floor_le (T + PilotCorridors.wallFraction I o π l.index)
  have h2 := Int.lt_floor_add_one (T + PilotCorridors.wallFraction I o π l.index)
  rw [abs_le]
  constructor <;> linarith

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The corridor meetings at a tracked sample** lie in their windows and are common vertices. -/
theorem corridor_meet_window (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (k l : ℤ) :
    P1.windowMeeting (((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4)
      (((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + 4)
      (((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4)
      (((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index + 4)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω),
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω)) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hs1 : Recipes.Primary.slope I < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hδ : (1 + Recipes.Primary.slope I) * (8 * (Recipes.Primary.slope I / 1000)) ≤ 4 := by
    nlinarith
  have hmeet : ∀ kA jB : ℤ, ∃ a b, P1.windowMeeting ((jB : ℝ) - 4) ((jB : ℝ) + 4)
      ((kA : ℝ) - PilotCorridors.wallFraction I o π jB - 4)
      ((kA : ℝ) - PilotCorridors.wallFraction I o π jB + 4)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω),
        RealizedAccess.road I o ⟨1, jB⟩ (withPhases I π ω)) a b := by
    intro kA jB
    obtain ⟨a, b, hab⟩ := (Deterministic.Slots.spareMeetings_of_sourceTracking
      (Recipes.Primary.geometry I o)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω))
      (fun j => PilotCorridors.phasedWall I o π j ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) (kA : ℝ) hn
      (fun j => (j : ℝ) * Recipes.Primary.slope I + PilotCorridors.wallFraction I o π j)
      (hA kA) hW).nonempty jB
    rw [Recipes.Primary.geometry_s_real, abs_of_nonneg hs0] at hab
    refine ⟨a, b, ?_⟩
    rw [PilotCorridors.road_wall_withPhases]
    exact PilotCorridors.windowMeeting_mono hab (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hca : RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) := by
    rw [PilotCorridors.centerLevel_comparison I o _ rfl]
    ring
  have hcb : RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index := by
    rw [PilotCorridors.centerLevel_wall I o h _ rfl]
    ring
  have hwin := PilotCorridors.meetPair_window
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω))
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B l (withPhases I π ω))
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
    (by rw [hca, hcb]; exact hmeet _ _)
  have hwin' : P1.windowMeeting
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
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω)) := hwin
  generalize (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω) =
    mA at hwin' ⊢
  generalize (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω) =
    mB at hwin' ⊢
  rw [hca, hcb] at hwin'
  exact hwin'

/-- **The segment term along an `A`-corridor** is at most the envelopes of `Sp + 9` unit windows. -/
theorem segA_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (hmult : 1 ≤ D.mult) (hW : 2 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW' : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤)
    (k l : ℤ) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π (CorridorTerm.segA k l) x ≤
      (∑ i ∈ Finset.range ((Sp : ℕ) + 8 + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
        (cellComp (RealizedAccess.corridorLabel Sp v 0 k)
          (((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4 + i + 1 / 2))
        (withPhases I π x)).toReal) / I.β := by
  have hβ := I.β_pos
  have hm1 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW' k l
  have hm2 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW' k (l + 1)
  have hidx : ((RealizedAccess.corridorLabel Sp v 1 (l + 1)).index : ℝ) =
      ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + ((Sp : ℕ) : ℝ) := by
    rw [PilotCorridors.corridorLabel_index_succ]; push_cast; ring
  rw [hidx] at hm2
  have hraw : RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π (CorridorTerm.segA k l) x =
      RealizedAccess.correctedCost hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 0 k)
        (withPhases I π x)
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x))
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k (l + 1) (withPhases I π x)) /
        I.β := rfl
  rw [hraw]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) hβ.le
  refine abs_correctedCost_chain_le hPF hp hMoment hμ D I o _ hmult hW (withPhases I π x)
    (cellComp (RealizedAccess.corridorLabel Sp v 0 k)) (cellComp_spec D I o _ rfl π x) hfin _
    ((Sp : ℕ) + 8) _ _ ?_ ?_
  · have h1 : ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4 ≤
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x)) := hm1.1
    have h2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x)) ≤
        ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + 4 := hm1.2.1
    push_cast
    exact ⟨by linarith, by linarith⟩
  · have h1 : ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + ((Sp : ℕ) : ℝ) - 4 ≤
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k (l + 1) (withPhases I π x)) := hm2.1
    have h2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k (l + 1) (withPhases I π x)) ≤
        ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + ((Sp : ℕ) : ℝ) + 4 := hm2.2.1
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- **The segment term along a `B`-corridor** is at most the envelopes of `Sp + 9` unit windows. -/
theorem segB_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (hmult : 1 ≤ D.mult) (hW : 2 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW' : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤)
    (l k : ℤ) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π (CorridorTerm.segB l k) x ≤
      (∑ i ∈ Finset.range ((Sp : ℕ) + 8 + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
        (cellWall (RealizedAccess.corridorLabel Sp v 1 l)
          (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index)
          (((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
            PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4 + i +
              1 / 2))
        (withPhases I π x)).toReal) / I.β := by
  have hβ := I.β_pos
  have hm1 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW' k l
  have hm2 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW' (k + 1) l
  have hidx : ((RealizedAccess.corridorLabel Sp v 0 (k + 1)).index : ℝ) =
      ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) + ((Sp : ℕ) : ℝ) := by
    rw [PilotCorridors.corridorLabel_index_succ]; push_cast; ring
  rw [hidx] at hm2
  have hraw : RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π (CorridorTerm.segB l k) x =
      RealizedAccess.correctedCost hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 l)
        (withPhases I π x)
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x))
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (k + 1) l (withPhases I π x)) /
        I.β := rfl
  rw [hraw]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) hβ.le
  refine abs_correctedCost_chain_le hPF hp hMoment hμ D I o _ hmult hW (withPhases I π x)
    _ (cellWall_spec D I hdiv o _ rfl π x) hfin _ ((Sp : ℕ) + 8) _ _ ?_ ?_
  · have h1 : ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) - PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4 ≤
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x)) := hm1.2.2.1
    have h2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x)) ≤
        ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) - PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index + 4 := hm1.2.2.2.1
    push_cast
    exact ⟨by linarith, by linarith⟩
  · have h1 : ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) + ((Sp : ℕ) : ℝ) - PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4 ≤
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (k + 1) l (withPhases I π x)) := hm2.2.2.1
    have h2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (k + 1) l (withPhases I π x)) ≤
        ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) + ((Sp : ℕ) : ℝ) - PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index + 4 := hm2.2.2.2.1
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- **The turn term at a meeting** is at most the envelope of the meeting's cell. -/
theorem turn_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (hmult : 1 ≤ D.mult) (hW : 5 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW' : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤)
    (k l : ℤ) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π (CorridorTerm.turn k l) x ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
        ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
        (withPhases I π x)).toReal / I.β := by
  have hβ := I.β_pos
  have hW5 : (5 : ℝ) ≤ (D.window : ℝ) := by exact_mod_cast hW
  have hm := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW' k l
  have h1 : ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4 ≤
      (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x)) := hm.1
  have h2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x)) ≤
      ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + 4 := hm.2.1
  have h3 : ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) - PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4 ≤
      (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x)) := hm.2.2.1
  have h4 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x)) ≤
      ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) - PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index + 4 := hm.2.2.2.1
  have h5 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x)) = (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x)) :=
    hm.2.2.2.2
  have hraw : RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π (CorridorTerm.turn k l) x =
      (RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 0 k)
          (withPhases I π x)
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π x)) -
        RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 l)
          (withPhases I π x)
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π x))) /
        I.β := rfl
  rw [hraw]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) hβ.le
  refine abs_switch_le_env hPF hp hMoment hμ D I o _
    (mem_nearLabels_of _ _ _ (by simp only [RealizedAccess.corridorLabel, ↓reduceIte]))
    (mem_nearLabels_of _ _ _ (by simp only [RealizedAccess.corridorLabel]; rfl))
    hmult _ (hfin _) ?_ ?_ ?_
  · show _ ∈ Icc _ _
    rw [PilotCorridors.centerLevel_comparison I o _ rfl _ π x]
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · show _ ∈ Icc _ _
    rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) _ rfl _ π x]
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · rw [P1.walkPoint_int, P1.walkPoint_int]
    exact congrArg toPlane h5

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
