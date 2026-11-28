/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ArrivalCost
import Mathlib.Tactic

/-! # The outgoing departure costs `β C⁺`

The mirror of `ArrivalCost.lean`. The outgoing route of slot `j` starts on the spare road at its
meeting with wall `j − 62`, follows that wall to the first link, the chain of the transition
`(1, j)` (whose lifts lie in `[0, 10s]`), wall `j` to its
meeting with the primary baseline, and the baseline to the cut `j + 1`. Every edge lies in the
transition band, so the route's cost in the original weights telescopes against `outgoingRaw`
(`departureCost_eq`, `ae_departureCost_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The outgoing rows measured from the transition world's start. -/
theorem transitionRow_one (I : Run P p S) (i J : ℤ) :
    Closure.Improvement.transitionRow I 1 i J = ((J : ℝ) - i + 1 / 2) * (I.plan.g.s : ℝ) +
      10 * (I.plan.g.s : ℝ) * (1 - ((J : ℝ) - i + 63 + 1 / 2) / 64) := by
  unfold Closure.Improvement.transitionRow transitionRowAbs outgoingRow
  rw [ite_eq_right (by decide : ¬((1 : Fin 2) = 0))]
  change ((J : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) +
      10 * (I.plan.g.s : ℝ) * (1 - ((J : ℝ) + 1 / 2 - ((i - 63 : ℤ) : ℝ)) / 64) -
        i * (I.plan.g.s : ℝ) = _
  push_cast
  ring

theorem transitionStart_one (j : ℤ) : transitionStart 1 j = j - 63 := by
  unfold transitionStart
  exact ite_eq_right (by decide)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The outgoing route of slot `j`.** Its edges are retained in the transition world and its
corrected cost there is the chain ends, the chain interior and the baseline piece. -/
theorem outgoingRoute_spec (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (hU1 : ∀ J, j - 63 + 1 ≤ J → J ≤ j - 63 + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o 1 j) J
          (Closure.Improvement.transitionRow I 1 j J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o 1 j) J
          (Closure.Improvement.transitionRow I 1 j J) ω κ =
          transitionLink hPF hp hMoment hμ I o 1 j J ω)
    (hWs : ∀ (J : ℤ) (u : ℝ),
      |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 1 j J ω) u) 0 - J| ≤
          4 * (Recipes.Primary.slope I / 1000) ∧
        |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 1 j J ω) u) 1 -
          ((wallHeight I (transitionKey I o 1 j) J ω + j * (I.plan.g.s : ℝ)) +
            (transitionWall I o 1 j J ω).1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hF : ∃ a b, P1.windowMeeting (((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((j - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) a b)
    {q : ℤ × SIPath} (hq : Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω = some q) :
    q.1 = (transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j - 62) ω).1 ∧
      (∀ d ∈ q.2.walk.darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (transitionKey I o 1 j)) ∧
      siCost I.f.h (transitionEnvironment I o 1 j ω) q.2 =
        chainEnds hPF hp hMoment hμ I o 1 j
            (transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
              (j - 62) ω).2
            (transitionMeeting I o 1 j (baselineRoad I o ω) 0 j ω).2 ω +
          chainInterior hPF hp hMoment hμ I o 1 j ω +
          P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 j ω) (baselineRoad I o ω)
            ((transitionMeeting I o 1 j (baselineRoad I o ω) 0 j ω).1 : ℝ)
            ((Closure.Output.totalCut I o (j + 1) ω : ℤ) : ℝ) := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hss : (I.plan.g.s : ℝ) * (I.plan.g.s : ℝ) ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hδ : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  unfold Closure.Output.outgoingRoute at hq
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨p₁, hp₁, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨pₑ, hpₑ, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨p_b, hp_b, h4⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h4
  have hL1 : ∀ J, j - 63 + 1 ≤ J → J ≤ j - 63 + 62 →
      0 ≤ rowLift I 1 j J ∧ rowLift I 1 j J ≤ 10 * (I.plan.g.s : ℝ) := by
    intro J h1 h2
    have h1' : (j : ℝ) - 63 + 1 ≤ J := by exact_mod_cast h1
    have h2' : (J : ℝ) ≤ j - 63 + 62 := by exact_mod_cast h2
    unfold rowLift
    rw [transitionRow_one]
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨hdc, hwa, hwb, hcost⟩ :=
    tChain_spec hPF hp hMoment hμ I o 1 j (j - 63) ω hU1 hWs hL1 61 le_rfl c hc
  have e63 : j - 63 + 1 + ((61 : ℕ) : ℤ) + 1 = j - 63 + 63 := by push_cast; ring
  have e62 : j - 63 + 1 + ((61 : ℕ) : ℤ) = j - 63 + 62 := by push_cast; ring
  rw [e63, e62] at hwb
  obtain ⟨h₁, rfl⟩ := forwardSI_spec hp₁
  obtain ⟨h₂, rfl⟩ := forwardSI_spec hpₑ
  obtain ⟨h₃, rfl⟩ := forwardSI_spec hp_b
  -- the two meeting windows
  have hFw := PilotPrimary.meetPair_spec _ _ _ _ _ _ hF
  have hEw := PilotPrimary.meetPair_spec _ _ _ _ _ _ hE
  have F3 : (((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I +
      10 * Recipes.Primary.slope I) -
      wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I ≤
      (transitionWall I o 1 j (j - 63 + 1) ω).1.2
        ((transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
          (j - 63 + 1) ω).2 : ℝ) := hFw.2.2.1
  have E4 : (transitionWall I o 1 j (j - 63 + 63) ω).1.2
      ((transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω).2 : ℝ) ≤
      (((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
        wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I :=
    hEw.2.2.2.1
  rw [hδ] at F3 E4
  push_cast at F3 E4
  have hr1 := transitionRow_one I j (j - 63 + 1)
  have hr62 := transitionRow_one I j (j - 63 + 62)
  push_cast at hr1 hr62
  -- every piece is in the band
  have hd₁ := portion_transition_edges I o 1 j (transitionWall I o 1 j (j - 63 + 1) ω) _ _ h₁
    (fun u hu₀ hu₁ => by
      have hc0 := (transitionWall I o 1 j (j - 63 + 1) ω).2.2.1 hu₀
      have hc1 := (transitionWall I o 1 j (j - 63 + 1) ω).2.2.1 hu₁
      refine wall_transPoint I o (j - 63 + 1) _ _ (hWs (j - 63 + 1)) u ?_ ?_
      · push_cast
        linarith
      · push_cast
        linarith)
  have hdₑ := portion_transition_edges I o 1 j (transitionWall I o 1 j (j - 63 + 63) ω) _ _ h₂
    (fun u hu₀ hu₁ => by
      have hc0 := (transitionWall I o 1 j (j - 63 + 63) ω).2.2.1 hu₀
      have hc1 := (transitionWall I o 1 j (j - 63 + 63) ω).2.2.1 hu₁
      refine wall_transPoint I o (j - 63 + 63) _ _ (hWs (j - 63 + 63)) u ?_ ?_
      · push_cast
        linarith
      · push_cast
        linarith)
  have hd_b := portion_transition_edges I o 1 j (baselineRoad I o ω) _ _ h₃
    (fun u _ _ => baseline_transPoint I o _ hR u)
  obtain ⟨hrc, hrd⟩ := siCost_chainSI I.f.h (transitionEnvironment I o 1 j ω) _ _ _ _ hr hd₁
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hdc
      · exact hdₑ
      · exact hd_b)
  refine ⟨by rw [show j - 63 + 1 = j - 62 by ring], hrd, ?_⟩
  rw [hrc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hcost, siCost_forwardPortion, siCost_forwardPortion, siCost_forwardPortion]
  simp only [chainValue, chainEnds, chainInterior, transitionStart_one]
  rw [Fin.sum_univ_eq_sum_range
      (fun n : ℕ => transitionLink hPF hp hMoment hμ I o 1 j (j - 63 + 1 + (n : ℤ)) ω) 62,
    Fin.sum_univ_eq_sum_range (fun n : ℕ => Deterministic.Slots.correctedOccurrenceCost I.f.h
      (transitionEnvironment I o 1 j ω) (transitionWall I o 1 j (j - 63 + 2 + (n : ℤ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 1 j) (j - 63 + 2 + (n : ℤ)) ω)
      (transitionCenter I o 1 j (j - 63 + 2 + (n : ℤ))
        (Closure.Improvement.transitionRow I 1 j (j - 63 + 1 + (n : ℤ))) ω)
      (transitionCenter I o 1 j (j - 63 + 2 + (n : ℤ))
        (Closure.Improvement.transitionRow I 1 j (j - 63 + 2 + (n : ℤ))) ω)) 61, e63, e62,
    show j - 63 + 63 = j by ring, show j - 63 + 62 = j - 1 by ring,
    show j - 63 + 1 = j - 62 by ring]
  simp only [P2.rawOccurrenceCost]
  ring

/-- **The departure cost of slot `j`** at one world point. -/
theorem departureCost_eq (I : Run P p S) (o : Fin 2) (ω : I.Ω) (j : ℤ)
    (hU1 : ∀ J, j - 63 + 1 ≤ J → J ≤ j - 63 + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o 1 j) J
          (Closure.Improvement.transitionRow I 1 j J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o 1 j) J
          (Closure.Improvement.transitionRow I 1 j J) ω κ =
          transitionLink hPF hp hMoment hμ I o 1 j J ω)
    (hWs : ∀ (J : ℤ) (u : ℝ),
      |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 1 j J ω) u) 0 - J| ≤
          4 * (Recipes.Primary.slope I / 1000) ∧
        |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 1 j J ω) u) 1 -
          ((wallHeight I (transitionKey I o 1 j) J ω + j * (I.plan.g.s : ℝ)) +
            (transitionWall I o 1 j J ω).1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hSp : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω)
    (hF : ∃ a b, P1.windowMeeting (((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((j - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) a b)
    (hj : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j) :
    Deterministic.Replacement.departureCost
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j hj) I.f.h (World.weights ω)
        (P2.interpolatedGauge I.f.h (World.weights ω) (spareRoad I o ω)
          (fun m => spareGauge hPF hp hMoment hμ I o m ω))
        (Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + 1) ω) =
      I.β * transition hPF hp hMoment hμ I o 1 j ω := by
  obtain ⟨q, hq, hok⟩ :=
    (PilotOutput.outgoingDeparture_isSome_iff hPF hp hMoment hμ I o j ω).mp hj.2
  obtain ⟨hq1, hqd, hqc⟩ := outgoingRoute_spec hPF hp hMoment hμ I o j ω hU1 hWs hR hF hE hq
  have hD : (Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j hj =
      ⟨q.1, q.2.walk.copy hok.1 hok.2.1, hok.2.2⟩ :=
    Option.get_of_eq_some hj.2
      (PilotOutput.outgoingDeparture_eq hPF hp hMoment hμ I o j ω hq hok)
  rw [hD]
  -- the original weights are the transition environment on the route and on the spare road
  have hWq : (walkCost (World.weights ω) q.2.walk : ℝ) =
      walkCost (transitionEnvironment I o 1 j ω) q.2.walk := by
    rw [Deterministic.Slots.walkCost_congr _
      (fun d hd => (World.environment_retained _ _ ω (hqd d hd)).symm)]
    rfl
  have hspare : ∀ i : ℤ, World.weights ω (edgeAt (spareRoad I o ω) i) =
      transitionEnvironment I o 1 j ω (edgeAt (spareRoad I o ω) i) := by
    intro i
    have h0 := spare_transPoint I o _ hSp (i : ℝ)
    have h1 := spare_transPoint I o _ hSp ((i + 1 : ℤ) : ℝ)
    rw [P1.walkPoint_int] at h0 h1
    exact (World.environment_retained _ _ ω
      (retained_of_transPoint I o 1 j _ _ ((spareRoad I o ω).2.1 i) h0 h1)).symm
  have hq0 : cutParameter (spareRoad I o ω)
      ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ) ≤ (q.1 : ℝ) := hok.2.2
  have hraw : P2.rawOccurrenceCost I.f.h (World.weights ω) (spareRoad I o ω)
      (cutParameter (spareRoad I o ω) ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ))
      (q.1 : ℝ) =
      P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 j ω) (spareRoad I o ω)
      (cutParameter (spareRoad I o ω) ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ))
      (q.1 : ℝ) :=
    rawOccurrenceCost_env_congr I.f.h (spareRoad I o ω)
      (K₀ := ⌊cutParameter (spareRoad I o ω)
        ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ)⌋) (K₁ := q.1)
      (fun i _ _ => hspare i) (Int.floor_le _) hq0 ((Int.floor_le _).trans hq0) le_rfl
  have hh : I.f.h (toPlane q.2.finish - toPlane q.2.start) =
      I.f.h (toPlane (Closure.Output.primaryVertex I o (j + 1) ω).val -
        toPlane ((spareRoad I o ω).1.1 q.1)) := by
    rw [hok.1, hok.2.1]
  have hsi : siCost I.f.h (transitionEnvironment I o 1 j ω) q.2 =
      (walkCost (transitionEnvironment I o 1 j ω) q.2.walk : ℝ) -
        I.f.h (toPlane (Closure.Output.primaryVertex I o (j + 1) ω).val -
          toPlane ((spareRoad I o ω).1.1 q.1)) := by
    unfold siCost
    rw [hh]
  -- the cut of I6
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  have htc : (cutPair I o (j + 1) ω).1 = Closure.Output.totalCut I o (j + 1) ω := by
    rw [show cutPair I o (j + 1) ω = D.pair (j + 1) from dite_eq_left (hcut (j + 1))]
    exact (D.totalPrimaryVertex_eq (j + 1)).1.symm
  have hβ := (beta_pos I).ne'
  dsimp only [Closure.Output.pieces]
  simp only [Deterministic.Replacement.departureCost, Deterministic.Replacement.correctedPathCost,
    Deterministic.Replacement.walkCost_copy_eq]
  rw [hWq, hraw, P2.interpolatedGauge_cut]
  unfold transition
  rw [ite_eq_right (by decide : ¬((1 : Fin 2) = 0)), mul_div_cancel₀ _ hβ]
  unfold outgoingRaw
  rw [htc, ← hq1]
  have e : (j + 1 - (Deterministic.Slots.transitionLength : ℤ)) = j - 63 := by
    unfold Deterministic.Slots.transitionLength
    push_cast
    ring
  rw [e]
  unfold spareCut
  linarith [hqc, hsi]

include hPF in
/-- **Almost surely every successful outgoing transition costs `β C⁺`.** -/
theorem ae_departureCost_eq (I : Run P p S) (hI : Side I) (o : Fin 2)
    (hU1 : ∀ᵐ ω ∂I.Q F, ∀ w j row,
      ((∃ o : Fin 2, ∃ i : ℤ, w = primaryKey o ∧ j = i ∧ row = Recipes.Primary.primaryRow I i) ∨
        ∃ o side : Fin 2, ∃ i : ℤ, ∃ t : Fin 62, w = transitionKey I o side i ∧
          j = transitionStart side i + 1 + (t : ℕ) ∧
          row = Closure.Improvement.transitionRow I side i j) →
      ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ =
          (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal)
    (hcut : ∀ᵐ ω ∂I.Q F, ∀ i, CutHit I o i ω)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ j : ℤ,
      (∃ a b, P1.windowMeeting (((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) a b) ∧
      (∃ a b, P1.windowMeeting (((j - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) a b)) :
    ∀ᵐ ω ∂I.Q F, ∀ j (hj : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j),
      Deterministic.Replacement.departureCost
          ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j hj) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (spareRoad I o ω)
            (fun m => spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + 1) ω) =
        I.β * transition hPF hp hMoment hμ I o 1 j ω := by
  filter_upwards [hU1, hcut, htr, PilotPrimary.ae_baseline_tracking I hPF o,
    PilotPrimary.ae_spare_tracking I hPF hI o, ae_transitionWall_tracking hPF I hI o]
    with ω hL hc hT hR hSp hW j hj
  have hsel : ∀ J, j - 63 + 1 ≤ J → J ≤ j - 63 + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o 1 j) J
          (Closure.Improvement.transitionRow I 1 j J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o 1 j) J
          (Closure.Improvement.transitionRow I 1 j J) ω κ =
          transitionLink hPF hp hMoment hμ I o 1 j J ω := by
    intro J h1 h2
    have ht : (J - (transitionStart 1 j + 1)).toNat < 62 := by rw [transitionStart_one]; omega
    have h0 := Int.toNat_of_nonneg
      (show (0 : ℤ) ≤ J - (transitionStart 1 j + 1) by rw [transitionStart_one]; omega)
    exact hL (transitionKey I o 1 j) J (Closure.Improvement.transitionRow I 1 j J)
      (Or.inr ⟨o, 1, j, ⟨_, ht⟩, rfl, by dsimp only; omega, rfl⟩)
  exact departureCost_eq hPF hp hMoment hμ I o ω j hsel
    (sloped_wall_tracking (Recipes.Primary.geometry I o) (fun J => transitionWall I o 1 j J ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000)
      (fun J => wallHeight I (transitionKey I o 1 j) J ω + j * (I.plan.g.s : ℝ)) (hW 1 j))
    hR hSp hc (hT j).1 (hT j).2 hj

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
