/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CorridorEndpoint
import Mathlib.Tactic

/-! # Integrable parts at the corridor meetings

At a phase template the corridor roads are world roads with a fixed displacement. Their complete
periods are integrable, and they track their nominal lines almost surely. A meeting index has its
clock in the meeting window or is `0` (`ae_abs_clock_meet_fst_le`). So the gauges of a corridor at
its meetings, and the raw costs of a corridor between two of its meetings, are integrable
(`RoadMoments`, with the parameters clamped on a null set).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotAccess

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The canonical meeting of `A`-corridor `k` and `B`-corridor `l` (as in `corridorGrid`). -/
abbrev corridorMeet (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (k l : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  Recipes.Primary.meetPair
    (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π ω))
    (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π ω))
    (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2 - 4)
    (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2 + 4)
    (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2 - 4)
    (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2 + 4)

theorem measurable_corridorMeet (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (k l : ℤ) :
    Measurable (corridorMeet I o Sp v π k l) :=
  measurable_meet_template I π o _ _ _

theorem ae_clock_meetA_le (hPF : IsIIDWeights P F) (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (k l : ℤ) : ∃ M : ℕ, ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) (withPhases I π ω)).1.2
        ((corridorMeet I o Sp v π k l ω).1 : ℝ)| ≤ (M : ℝ) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  refine ⟨⌈|RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω₀) - 1 / 2| + 5⌉₊, ?_⟩
  have h := ae_abs_clock_meet_fst_le hPF I hfine π o (RealizedAccess.corridorLabel Sp v 0 k)
    (RealizedAccess.corridorLabel Sp v 1 l)
    (fun ω => RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2)
    (fun ω => RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2) _
    (abs_centerLevel_template_le I π o _ _ ω₀)
  filter_upwards [h] with ω hω
  exact hω.trans (Nat.le_ceil _)

theorem ae_clock_meetB_le (hPF : IsIIDWeights P F) (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (k l : ℤ) : ∃ M : ℕ, ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) (withPhases I π ω)).1.2
        ((corridorMeet I o Sp v π k l ω).2 : ℝ)| ≤ (M : ℝ) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  refine ⟨⌈|RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω₀) - 1 / 2| + 5⌉₊, ?_⟩
  have h := ae_abs_clock_meet_snd_le hPF I hfine π o (RealizedAccess.corridorLabel Sp v 0 k)
    (RealizedAccess.corridorLabel Sp v 1 l)
    (fun ω => RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2)
    (fun ω => RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π ω) - 1 / 2) _
    (abs_centerLevel_template_le I π o _ _ ω₀)
  filter_upwards [h] with ω hω
  exact hω.trans (Nat.le_ceil _)

/-- **The raw cost of a road between two parameters of a.s. bounded clock is integrable**, at a
template. -/
theorem integrable_rawCost_template (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) {u v : I.Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) (M : ℕ)
    (hub : ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 (u ω)| ≤ (M : ℝ))
    (hvb : ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 (v ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o (withPhases I π ω))
      (RealizedAccess.road I o ℓ (withPhases I π ω)) (u ω) (v ω)) (I.Q F) := by
  obtain ⟨u', hu'm, hu'b, hu'e⟩ := exists_clamp I (measurable_road_template I π o ℓ) hu M hub
  obtain ⟨v', hv'm, hv'b, hv'e⟩ := exists_clamp I (measurable_road_template I π o ℓ) hv M hvb
  refine (integrable_rawCost_of_clock_bounds I (measurable_road_template I π o ℓ)
    (measurable_environment_template I π o) (integrable_periodCost_template I π o ℓ hPF)
    (fun ω => norm_displacement_le I o ℓ (withPhases I π ω)) (ae_tracking_template I π o ℓ hPF)
    I.f.h hu'm hv'm M hu'b hv'b).congr ?_
  filter_upwards [hu'e, hv'e] with ω h1 h2
  rw [h1, h2]

section Parts

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The gauge of a road at a parameter of a.s. bounded clock is integrable**, at a template. -/
theorem integrable_gauge_template (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) {u : I.Ω → ℝ}
    (hu : Measurable u) (M : ℕ)
    (hub : ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => RealizedAccess.gauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) (u ω))
      (I.Q F) :=
  integrable_interpolatedGauge_of_clock_bound_ae I (measurable_road_template I π o ℓ)
    (measurable_environment_template I π o) (integrable_periodCost_template I π o ℓ hPF)
    (fun ω => norm_displacement_le I o ℓ (withPhases I π ω)) (ae_tracking_template I π o ℓ hPF)
    I.f.h (fun j ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) j)
    (fun _ => (Proofs.PilotPrimary.measurable_phasedGauge hPF hp hMoment hμ I _).comp
      (measurable_withPhases I π))
    (fun _ => integrable_phasedGauge_template hPF hp hMoment hμ I π _) hu M hub

end Parts

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
