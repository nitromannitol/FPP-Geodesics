/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.SpareMeetings

/-! # The transition meetings are physical

The initial and terminal baseline pieces of a transition meet the chain walls `k + 1` and `k + 63`.
The argument is the one for the tracking meetings (`Tracking.lean`), in the transition world
`(o, side, i)` (start `i • period`), with the entry and exit roads at transverse heights `0`
(primary baseline) and `10 s` (spare baseline): both roads and all walls of every transition world
track their nominal lines almost surely (`Tracking.lean`), and `spareMeetings_of_sourceTracking`
supplies every meeting. A wall's height in the transition world is its absolute height minus `i s`
(`wallHeight_eq`), which is exactly the shift between the transition rows and the start-relative
wall heights.

The statements below spell out `MeetHit`/`TransitionHit` of `Closure/Improvement/Transitions.lean`;
they agree with them definitionally.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A road at transverse height `lift`, tracked along `A`, meets every tracked wall `j` of a world
of orientation `o` with start `i • period` in the canonical window centred at road parameter
`j` and start-relative height `(j - i) s + lift`. -/
theorem meetHit_of_tracking (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (ω : I.Ω) (R : ParametrizedWalk) (lift : ℝ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        lift • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j) ω :
              ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (j : ℤ) :
    ∃ a b, P1.windowMeeting ((j : ℝ) - Recipes.Primary.cutRadius I)
      ((j : ℝ) + Recipes.Primary.cutRadius I)
      ((((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (Gauges.worldKey kind o (i • I.periods o)) j ω -
        Recipes.Primary.heightRadius I)
      ((((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (Gauges.worldKey kind o (i • I.periods o)) j ω +
        Recipes.Primary.heightRadius I)
      (R, Links.wall I (Gauges.worldKey kind o (i • I.periods o)) j ω) a b := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs : ((Recipes.Primary.geometry I o).s : ℝ) = Recipes.Primary.slope I :=
    Recipes.Primary.geometry_s_real I o
  have habs : |Recipes.Primary.slope I| = Recipes.Primary.slope I :=
    abs_of_nonneg (Recipes.Primary.slope_nonneg I)
  have hh := wallHeight_eq I kind o i j h ω
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := (spareMeetings_of_sourceTracking
    (Recipes.Primary.geometry I o) R
    (fun j => Links.wall I (Gauges.worldKey kind o (i • I.periods o)) j ω) (I.n : ℝ)
    (Recipes.Primary.slope I / 1000) lift hn
    (fun j => (j : ℝ) * Recipes.Primary.slope I +
      ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j) ω :
        ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) hR hW).nonempty j
  refine ⟨a, b, ?_⟩
  show _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ = _
  refine ⟨le_trans (le_of_eq ?_) h1, le_trans h2 (le_of_eq ?_), le_trans (le_of_eq ?_) h3,
    le_trans h4 (le_of_eq ?_), h5⟩
  · unfold Recipes.Primary.cutRadius
    ring
  · unfold Recipes.Primary.cutRadius
    ring
  · rw [hh, hs, habs]
    unfold Recipes.Primary.heightRadius Recipes.Primary.cutRadius
    push_cast
    ring
  · rw [hh, hs, habs]
    unfold Recipes.Primary.heightRadius Recipes.Primary.cutRadius
    push_cast
    ring

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **Almost surely, for every transition, both canonical meetings of the chain with the
entry and exit baselines are nonempty windows** (`TransitionHit`, spelled out). -/
theorem ae_transitionHit (I : Run P p S) (hPF : IsIIDWeights P F)
    (hI : Closure.Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (side : Fin 2) (i : ℤ),
      (∃ a b, P1.windowMeeting
        (((transitionStart side i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((transitionStart side i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
            (if side = 0 then 0 else 10 * Recipes.Primary.slope I)) -
          wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω -
          Recipes.Primary.heightRadius I)
        ((((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
            (if side = 0 then 0 else 10 * Recipes.Primary.slope I)) -
          wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω +
          Recipes.Primary.heightRadius I)
        ((if side = 0 then baselineRoad I o ω else spareRoad I o ω),
          Links.wall I (transitionKey I o side i) (transitionStart side i + 1) ω) a b) ∧
      (∃ a b, P1.windowMeeting
        (((transitionStart side i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((transitionStart side i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
            (if side = 0 then 10 * Recipes.Primary.slope I else 0)) -
          wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω -
          Recipes.Primary.heightRadius I)
        ((((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
            (if side = 0 then 10 * Recipes.Primary.slope I else 0)) -
          wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω +
          Recipes.Primary.heightRadius I)
        ((if side = 0 then spareRoad I o ω else baselineRoad I o ω),
          Links.wall I (transitionKey I o side i) (transitionStart side i + 63) ω) a b) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hwalls : ∀ᵐ ω ∂I.Q F, ∀ (side : Fin 2) (i : ℤ) (j : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) j) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
    rw [ae_all_iff]
    intro side
    rw [ae_all_iff]
    intro i
    exact ae_wall_tracking I hPF o _ (i • I.periods o) h
  filter_upwards [ae_baseline_tracking I hPF o, ae_spare_tracking I hPF hI o, hwalls]
    with ω hB hS hW side i
  have hB' : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (baselineRoad I o ω) u -
      ((baselineRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        (0 : ℝ) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000 := by
    intro u
    rw [zero_smul, add_zero]
    exact hB u
  rw [transitionKey_eq]
  by_cases hs : side = 0
  · subst hs
    simp only [↓reduceIte]
    exact ⟨meetHit_of_tracking I _ o i h ω _ 0 hB' (hW 0 i) _,
      meetHit_of_tracking I _ o i h ω _ _ hS (hW 0 i) _⟩
  · simp only [hs, ↓reduceIte]
    have hW' := hW side i
    simp only [hs, ↓reduceIte] at hW'
    exact ⟨meetHit_of_tracking I _ o i h ω _ _ hS hW' _,
      meetHit_of_tracking I _ o i h ω _ 0 hB' hW' _⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
