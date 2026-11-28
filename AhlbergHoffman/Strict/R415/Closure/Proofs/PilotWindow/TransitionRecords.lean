/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.RouteShift
import Mathlib.Tactic

/-! # Spare road and transition records of two samples

The incoming arrival of a slot is its localized route when the route starts at the slot's vertex
and meets the spare road before the marked cut; its occurrence is the route's spare meeting and its
path the route's walk. When both samples have an arrival, the route agreement (routes equal up to
the spare renumbering `d`) gives arrivals with occurrences moved by `d` and the same walk
(`incomingArrival_shift`); the occurrence is a spare meeting, inside the shift range of the spare
window (`localIncomingRoute_fst`). Departures are symmetric. The tests themselves are hypotheses of
the statement below, so the slot vertices are not needed.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Deterministic.Replacement (SpareArrival SpareDeparture)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

section Records

variable {I : Run P p S} {o : Fin 2} {j : ℤ} {ω ω' : I.Ω}

/-- The occurrence of an incoming route is its spare meeting. -/
theorem localIncomingRoute_fst {q : ℤ × SIPath}
    (h : Output.localIncomingRoute hPF hp hMoment hμ I o j ω = some q) :
    q.1 = (localTransitionMeeting I o 0 j (spareRoad I o ω) (10 * Recipes.Primary.slope I) (j + 63)
      ω).1 := by
  unfold Output.localIncomingRoute at h
  dsimp only at h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₀, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₁, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pₑ, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- The occurrence of an outgoing route is its spare meeting. -/
theorem localOutgoingRoute_fst {q : ℤ × SIPath}
    (h : Output.localOutgoingRoute hPF hp hMoment hμ I o j ω = some q) :
    q.1 = (localTransitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
      (j - 63 + 1) ω).1 := by
  unfold Output.localOutgoingRoute at h
  dsimp only at h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p₁, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pₑ, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p_b, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- **Arrivals of shifted routes**: occurrence moved by `d`, the same walk. -/
theorem incomingArrival_shift {d : ℤ}
    (hr : Output.localIncomingRoute hPF hp hMoment hμ I o j ω' =
      (Output.localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2))
    {A : SpareArrival (spareRoad I o ω) (Output.primaryVertex I o j ω).val
      (cutParameter (spareRoad I o ω) ((j + Deterministic.Slots.transitionLength : ℤ) : ℝ))}
    {A' : SpareArrival (spareRoad I o ω') (Output.primaryVertex I o j ω').val
      (cutParameter (spareRoad I o ω') ((j + Deterministic.Slots.transitionLength : ℤ) : ℝ))}
    (hA : Output.localIncomingArrival hPF hp hMoment hμ I o j ω = some A)
    (hA' : Output.localIncomingArrival hPF hp hMoment hμ I o j ω' = some A') :
    A'.occurrence = A.occurrence + d ∧
      (∃ q, Output.localIncomingRoute hPF hp hMoment hμ I o j ω = some q ∧ A.occurrence = q.1) ∧
      Recipes.Output.WalkShift A.path A'.path 0 := by
  unfold Output.localIncomingArrival at hA hA'
  obtain ⟨q, hq, hA⟩ := Option.bind_eq_some_iff.mp hA
  rw [hr, hq] at hA'
  simp only [Option.map_some, Option.bind_some] at hA'
  split_ifs at hA with hc
  split_ifs at hA' with hc'
  cases hA
  cases hA'
  exact ⟨rfl, ⟨q, hq, rfl⟩, (Recipes.Output.WalkShift.copy_left _ _).mpr
    ((Recipes.Output.WalkShift.copy_right _ _).mpr (Recipes.Output.WalkShift.refl _))⟩

/-- **Departures of shifted routes**: occurrence moved by `d`, the same walk. -/
theorem outgoingDeparture_shift {d : ℤ}
    (hr : Output.localOutgoingRoute hPF hp hMoment hμ I o j ω' =
      (Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2))
    {D : SpareDeparture (spareRoad I o ω)
      (cutParameter (spareRoad I o ω) ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ))
      (Output.primaryVertex I o (j + 1) ω).val}
    {D' : SpareDeparture (spareRoad I o ω')
      (cutParameter (spareRoad I o ω') ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ))
      (Output.primaryVertex I o (j + 1) ω').val}
    (hD : Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω = some D)
    (hD' : Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω' = some D') :
    D'.occurrence = D.occurrence + d ∧
      (∃ q, Output.localOutgoingRoute hPF hp hMoment hμ I o j ω = some q ∧ D.occurrence = q.1) ∧
      Recipes.Output.WalkShift D.suffix D'.suffix 0 := by
  unfold Output.localOutgoingDeparture at hD hD'
  obtain ⟨q, hq, hD⟩ := Option.bind_eq_some_iff.mp hD
  rw [hr, hq] at hD'
  simp only [Option.map_some, Option.bind_some] at hD'
  split_ifs at hD with hc
  split_ifs at hD' with hc'
  cases hD
  cases hD'
  exact ⟨rfl, ⟨q, hq, rfl⟩, (Recipes.Output.WalkShift.copy_left _ _).mpr
    ((Recipes.Output.WalkShift.copy_right _ _).mpr (Recipes.Output.WalkShift.refl _))⟩

end Records

variable (I : Run P p S)

/-- **The spare road and transition records of two samples agree**, from the route agreement. -/
theorem localTransitions_agree_of (hI : Side I) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ)
    (hR : ∃ d : ℤ, Output.WindowAgree (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70)
        ((s₁ : ℝ) + 70) d ∧
      (∀ j ∈ Icc s₀ s₁, Output.localIncomingRoute hPF hp hMoment hμ I o j ω' =
        (Output.localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) ∧
      (∀ j ∈ Icc s₀ s₁, Output.localOutgoingRoute hPF hp hMoment hμ I o j ω' =
        (Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2))) :
    ∃ q₀ q₁ d : ℤ,
      (∀ q ∈ Icc q₀ q₁, (Output.localPieces hPF hp hMoment hμ I o ω).spare.1.1 q =
        (Output.localPieces hPF hp hMoment hμ I o ω').spare.1.1 (q + d)) ∧
      (∀ j ∈ Icc s₀ s₁,
        ∀ (h : Output.localIncomingTest hPF hp hMoment hμ I o ω j)
          (h' : Output.localIncomingTest hPF hp hMoment hμ I o ω' j),
          ((Output.localPieces hPF hp hMoment hμ I o ω').incoming j h').occurrence =
              ((Output.localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence + d ∧
            ((Output.localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence ∈ Icc q₀ q₁ ∧
            Recipes.Output.WalkShift ((Output.localPieces hPF hp hMoment hμ I o ω).incoming j h).path
              ((Output.localPieces hPF hp hMoment hμ I o ω').incoming j h').path 0) ∧
      (∀ j ∈ Icc s₀ s₁,
        ∀ (h : Output.localOutgoingTest hPF hp hMoment hμ I o ω j)
          (h' : Output.localOutgoingTest hPF hp hMoment hμ I o ω' j),
          ((Output.localPieces hPF hp hMoment hμ I o ω').outgoing j h').occurrence =
              ((Output.localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence + d ∧
            ((Output.localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence ∈ Icc q₀ q₁ ∧
            Recipes.Output.WalkShift ((Output.localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix
              ((Output.localPieces hPF hp hMoment hμ I o ω').outgoing j h').suffix 0) := by
  obtain ⟨d, hd, hin, hout⟩ := hR
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  refine ⟨⌊cutParameter (spareRoad I o ω) ((s₀ : ℝ) - 70)⌋,
    ⌈P1.lastParameter (spareRoad I o ω) ((s₁ : ℝ) + 70)⌉, d,
    fun q hq => (hd.pos q hq.1 hq.2).symm, fun j hj h h' => ?_, fun j hj h h' => ?_⟩
  · have hj0 : (s₀ : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj1 : (j : ℝ) ≤ s₁ := by exact_mod_cast hj.2
    obtain ⟨e1, ⟨q, hq, e2⟩, e3⟩ := incomingArrival_shift hPF hp hMoment hμ (hin j hj)
      (Option.eq_some_of_isSome h.2) (Option.eq_some_of_isSome h'.2)
    refine ⟨e1, ?_, e3⟩
    have hq1 := localIncomingRoute_fst hPF hp hMoment hμ hq
    obtain ⟨r1, r2, -, -⟩ := localTransitionMeeting_range I hI o 0 j (j + 63) (spareRoad I o ω)
      (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
    change ((Output.localIncomingArrival hPF hp hMoment hμ I o j ω).get h.2).occurrence ∈ _
    rw [e2, hq1]
    exact ⟨r1, r2⟩
  · have hj0 : (s₀ : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj1 : (j : ℝ) ≤ s₁ := by exact_mod_cast hj.2
    obtain ⟨e1, ⟨q, hq, e2⟩, e3⟩ := outgoingDeparture_shift hPF hp hMoment hμ (hout j hj)
      (Option.eq_some_of_isSome h.2) (Option.eq_some_of_isSome h'.2)
    refine ⟨e1, ?_, e3⟩
    have hq1 := localOutgoingRoute_fst hPF hp hMoment hμ hq
    obtain ⟨r1, r2, -, -⟩ := localTransitionMeeting_range I hI o 1 j (j - 63 + 1) (spareRoad I o ω)
      (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
    change ((Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).get h.2).occurrence ∈ _
    rw [e2, hq1]
    exact ⟨r1, r2⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
