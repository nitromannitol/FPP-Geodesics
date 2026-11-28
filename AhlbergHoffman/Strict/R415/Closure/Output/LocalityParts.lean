/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.PieceIdentities
public import AhlbergHoffman.Strict.R415.Closure.Output.PiecesOffset
public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Output.WindowData
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.PrimaryInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.TransitionInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.SpareInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.LinkShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.RouteShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.PrimaryWalks
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.TransitionRecords
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.CutGauges
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.TransitionTests

/-! # The split of `localPiecesAgree` through window-local inputs

`localPiecesAgree` is deterministic: two worlds agreeing on the primitives of the world tube of
`[a, b]` agree, on the slot window `[slotLow R a, slotHigh R b]`, in every localized flag and piece,
up to one renumbering `d` of the spare road. A first split would apply the locality statements for
the localized fields and the agreement lemmas of the earlier construction; those assume agreement
on full slab strips and conclude equality of whole walls, and no slab strip lies in a tube. The
localized layer reads walls only near their origins, roads only on clock windows and environments
only on boxes, so `localPiecesAgree` factors through the window inputs of
`Closure/Output/WindowData.lean`:

* **Tube to inputs** (`AdmissibleRoad.locality`: a window record is a function of its
  radius-10 tube inputs; the tube of a wall window `[−3, 3]` and of the road windows lie in the world
  tube once `L ≥ ROut(H, R)`; phased gauges read registration squares):
  - `tube_primaryInputs`: the primary inputs; `tube_transitionInputs`: the transition inputs;
    `tube_spareInputs`: the spare inputs.
* **Inputs to pieces** (deterministic congruences under consistent renumberings: raw costs between
  occurrences, interpolated gauges indexed by clock periods, relative link codes, lattice walks,
  `localMeetPair` with local fallbacks):
  - `localCrossing_agree`: links: the crossing class, `localInfimum` and the selected link;
  - `localRoutes_agree`: the localized transition routes, up to the spare renumbering;
  - `localFlags_agree`: flags; `localTests_agree`: tests; `localPrimary_agree`: vertices and
    primary walks; `localTransitions_agree`: spare road and transition records.

`localPiecesAgree` is proved below from these statements (`localPiecesAgree_of_parts`);
`localCrossing_agree` and `localRoutes_agree` enter through the premises of the others.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts

open Integrator Recipes Recipes.Output Deterministic.Replacement Closure.Output

/-- The left end of the slot window of `[a, b]`: `s₀ + maskRadius + spanBound = ⌊a⌋ − 1 < a`. -/
def slotLow (R : ℕ) (a : ℝ) : ℤ := ⌊a⌋ - maskRadius R - spanBound R - 1

/-- The right end of the slot window of `[a, b]`: `s₁ − maskRadius − 2 spanBound = ⌈b⌉ + 1 > b`. -/
def slotHigh (R : ℕ) (b : ℝ) : ℤ := ⌈b⌉ + maskRadius R + 2 * spanBound R + 1

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Tube to primary inputs** (`tube_primaryInputs`). Worlds agreeing on the world tube
agree in the primary inputs of the slot window: the walls near their origins and their marked gauges
(registration squares), their height offsets (phases in the tube), the environment on the
slot boxes, and the baseline window (`PilotReplacement.worldRoad_windowShift`). -/
theorem tube_primaryInputs_obligation :
    ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' (slotLow R a) (slotHigh R b) := by
  refine ⟨fun H R => ((maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 2) +
    5 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 100, ?_⟩
  intro S I hI R o L hL a b hab ω ω' hω
  have hM : (0 : ℤ) ≤ maskRadius R := by
    simp only [maskRadius, clusterLength, clusterMargin, clusterGap]; omega
  have hSp : (0 : ℤ) ≤ spanBound R := by
    simp only [spanBound, clusterLength, clusterMargin]; omega
  have hM' : (0 : ℝ) ≤ maskRadius R := by exact_mod_cast hM
  have hSp' : (0 : ℝ) ≤ spanBound R := by exact_mod_cast hSp
  refine Proofs.PilotWindow.primaryInputs_of_tube hPF hp hMoment hμ I hI o hab
    (K := (maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 2) (by linarith) hL ?_ ?_ ?_ ω ω' hω
  · have h1 : ⌊a⌋ ≤ ⌈b⌉ := (Int.floor_le_ceil a).trans (Int.ceil_mono hab)
    unfold slotLow slotHigh
    omega
  · have h1 := Int.lt_floor_add_one a
    have h2 : ((slotLow R a : ℤ) : ℝ) = (⌊a⌋ : ℝ) - (maskRadius R : ℝ) - (spanBound R : ℝ) - 1 := by
      unfold slotLow; push_cast; ring
    rw [h2]
    linarith
  · have h1 := Int.ceil_lt_add_one b
    have h2 : ((slotHigh R b : ℤ) : ℝ) = (⌈b⌉ : ℝ) + (maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 1 := by
      unfold slotHigh; push_cast; ring
    rw [h2]
    linarith

/-- Proof of `tube_primaryInputs`. -/
theorem tube_primaryInputs :
    ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' (slotLow R a) (slotHigh R b) := by
  exact tube_primaryInputs_obligation hPF hp hMoment hμ

/-- **Tube to transition inputs** (`tube_transitionInputs`). The same in the joint world
of every transition of the window (origin at column `i`, walls at absolute columns, registrations at
relative column `j − i`). -/
theorem tube_transitionInputs_obligation :
    ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        TransitionInputsAgree hPF hp hMoment hμ I o ω ω' (slotLow R a) (slotHigh R b) := by
  refine ⟨fun H R => ((maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 2) +
    5 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 200, ?_⟩
  intro S I hI R o L hL a b hab ω ω' hω
  have hM : (0 : ℤ) ≤ maskRadius R := by
    simp only [maskRadius, clusterLength, clusterMargin, clusterGap]; omega
  have hSp : (0 : ℤ) ≤ spanBound R := by
    simp only [spanBound, clusterLength, clusterMargin]; omega
  have hM' : (0 : ℝ) ≤ maskRadius R := by exact_mod_cast hM
  have hSp' : (0 : ℝ) ≤ spanBound R := by exact_mod_cast hSp
  refine Proofs.PilotWindow.transitionInputs_of_tube hPF hp hMoment hμ I hI o hab
    (K := (maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 2) (by linarith) hL ?_ ?_ ω ω' hω
  · have h1 := Int.lt_floor_add_one a
    have h2 : ((slotLow R a : ℤ) : ℝ) = (⌊a⌋ : ℝ) - (maskRadius R : ℝ) - (spanBound R : ℝ) - 1 := by
      unfold slotLow; push_cast; ring
    rw [h2]
    linarith
  · have h1 := Int.ceil_lt_add_one b
    have h2 : ((slotHigh R b : ℤ) : ℝ) = (⌈b⌉ : ℝ) + (maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 1 := by
      unfold slotHigh; push_cast; ring
    rw [h2]
    linarith

/-- Proof of `tube_transitionInputs`. -/
theorem tube_transitionInputs :
    ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        TransitionInputsAgree hPF hp hMoment hμ I o ω ω' (slotLow R a) (slotHigh R b) := by
  exact tube_transitionInputs_obligation hPF hp hMoment hμ

/-- **Tube to spare inputs** (`tube_spareInputs`). The spare road window and the
spare gauges (fresh comparison world). -/
theorem tube_spareInputs_obligation :
    ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        SpareInputsAgree hPF hp hMoment hμ I o ω ω' (slotLow R a) (slotHigh R b) := by
  refine ⟨fun H R => ((maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 2) +
    5 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 200, ?_⟩
  intro S I hI R o L hL a b hab ω ω' hω
  have hM : (0 : ℤ) ≤ maskRadius R := by
    simp only [maskRadius, clusterLength, clusterMargin, clusterGap]; omega
  have hSp : (0 : ℤ) ≤ spanBound R := by
    simp only [spanBound, clusterLength, clusterMargin]; omega
  have hM' : (0 : ℝ) ≤ maskRadius R := by exact_mod_cast hM
  have hSp' : (0 : ℝ) ≤ spanBound R := by exact_mod_cast hSp
  refine Proofs.PilotWindow.spareInputs_of_tube hPF hp hMoment hμ I hI o hab
    (K := (maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 2) (by linarith) hL ?_ ?_ ?_ ω ω' hω
  · have h1 : ⌊a⌋ ≤ ⌈b⌉ := (Int.floor_le_ceil a).trans (Int.ceil_mono hab)
    unfold slotLow slotHigh
    omega
  · have h1 := Int.lt_floor_add_one a
    have h2 : ((slotLow R a : ℤ) : ℝ) = (⌊a⌋ : ℝ) - (maskRadius R : ℝ) - (spanBound R : ℝ) - 1 := by
      unfold slotLow; push_cast; ring
    rw [h2]
    linarith
  · have h1 := Int.ceil_lt_add_one b
    have h2 : ((slotHigh R b : ℤ) : ℝ) = (⌈b⌉ : ℝ) + (maskRadius R : ℝ) + 2 * (spanBound R : ℝ) + 1 := by
      unfold slotHigh; push_cast; ring
    rw [h2]
    linarith

/-- Proof of `tube_spareInputs`. -/
theorem tube_spareInputs :
    ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        SpareInputsAgree hPF hp hMoment hμ I o ω ω' (slotLow R a) (slotHigh R b) := by
  exact tube_spareInputs_obligation hPF hp hMoment hμ

/-- **Links** (`localCrossing_agree`). Walls agreeing near their origins up to
renumberings `d₀, d₁`, with equal heights, marked gauges and link-box environment, have the same
crossing class up to the renumbering (`CrossingOf`), hence the same `localInfimum`; the
relative codes, their eligibility and costs agree, so the selected link agrees with occurrences
moved by `d₀, d₁` and the same lattice walk. -/
theorem localCrossing_agree_obligation :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (w : WorldKey) (j : ℤ) (row : ℝ) (ω ω' : I.Ω) (d₀ d₁ : ℤ),
      WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀ →
      WindowAgree (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁ →
      Closure.Improvement.wallHeight I w j ω = Closure.Improvement.wallHeight I w j ω' →
      Closure.Improvement.wallHeight I w (j + 1) ω = Closure.Improvement.wallHeight I w (j + 1) ω' →
      |row - Closure.Improvement.wallHeight I w j ω| ≤ 2 →
      |row - Closure.Improvement.wallHeight I w (j + 1) ω| ≤ 2 →
      (∀ k ∈ Icc (-4 : ℤ) 4, Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω k =
        Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω' k) →
      (∀ k ∈ Icc (-4 : ℤ) 4, Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k =
        Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k) →
      (∀ e ∈ Closure.Improvement.linkBox I w j row,
        Gauges.environment I w ω e = Gauges.environment I w ω' e) →
      Closure.Improvement.localInfimum hPF hp hMoment hμ I w j row ω' =
          Closure.Improvement.localInfimum hPF hp hMoment hμ I w j row ω ∧
        localSelectedLink hPF hp hMoment hμ I w j row ω' =
          (localSelectedLink hPF hp hMoment hμ I w j row ω).map fun q => ((q.1.1 + d₀, q.1.2 + d₁), q.2) := by
  intro S I _ w j row ω ω' d₀ d₁ h0 h1 hh0 hh1 hr0 hr1 hg0 hg1 henv
  exact Proofs.PilotWindow.localCrossing_agree_of hPF hp hMoment hμ I w j row ω ω' d₀ d₁ h0 h1 hh0 hh1
    hr0 hr1 hg0 hg1 henv

/-- Proof of `localCrossing_agree`. -/
theorem localCrossing_agree :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (w : WorldKey) (j : ℤ) (row : ℝ) (ω ω' : I.Ω) (d₀ d₁ : ℤ),
      WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀ →
      WindowAgree (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁ →
      Closure.Improvement.wallHeight I w j ω = Closure.Improvement.wallHeight I w j ω' →
      Closure.Improvement.wallHeight I w (j + 1) ω = Closure.Improvement.wallHeight I w (j + 1) ω' →
      |row - Closure.Improvement.wallHeight I w j ω| ≤ 2 →
      |row - Closure.Improvement.wallHeight I w (j + 1) ω| ≤ 2 →
      (∀ k ∈ Icc (-4 : ℤ) 4, Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω k =
        Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω' k) →
      (∀ k ∈ Icc (-4 : ℤ) 4, Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k =
        Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k) →
      (∀ e ∈ Closure.Improvement.linkBox I w j row,
        Gauges.environment I w ω e = Gauges.environment I w ω' e) →
      Closure.Improvement.localInfimum hPF hp hMoment hμ I w j row ω' =
          Closure.Improvement.localInfimum hPF hp hMoment hμ I w j row ω ∧
        localSelectedLink hPF hp hMoment hμ I w j row ω' =
          (localSelectedLink hPF hp hMoment hμ I w j row ω).map fun q => ((q.1.1 + d₀, q.1.2 + d₁), q.2) := by
  exact localCrossing_agree_obligation hPF hp hMoment hμ

/-- **Transition routes** (`localRoutes_agree`). Under the window inputs the
localized routes agree, with the spare meeting occurrence moved by the spare renumbering `d`:
transition meetings (`localMeetPair` with local fallbacks) move by the roads' renumberings, chains of
selected links agree by `localCrossing_agree`, forward wall arms and baseline portions are the same
lattice walks. -/
theorem localRoutes_agree_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree) :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ),
      PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ → TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
        ∃ d : ℤ, WindowAgree (Closure.Improvement.spareRoad I o ω) (Closure.Improvement.spareRoad I o ω')
            ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d ∧
          (∀ j ∈ Icc s₀ s₁, localIncomingRoute hPF hp hMoment hμ I o j ω' =
            (localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) ∧
          (∀ j ∈ Icc s₀ s₁, localOutgoingRoute hPF hp hMoment hμ I o j ω' =
            (localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) := by
  intro S I hI o ω ω' s₀ s₁ hP hT hS
  exact Proofs.PilotWindow.localRoutes_agree_of hPF hp hMoment hμ I hI o ω ω' s₀ s₁
    (fun w j row d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      (h0 hPF hp hMoment hμ S I hI w j row ω ω' d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8).2) hP hT hS

/-- Proof of `localRoutes_agree`. -/
theorem localRoutes_agree :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ),
      PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ → TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
        ∃ d : ℤ, WindowAgree (Closure.Improvement.spareRoad I o ω) (Closure.Improvement.spareRoad I o ω')
            ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d ∧
          (∀ j ∈ Icc s₀ s₁, localIncomingRoute hPF hp hMoment hμ I o j ω' =
            (localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) ∧
          (∀ j ∈ Icc s₀ s₁, localOutgoingRoute hPF hp hMoment hμ I o j ω' =
            (localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) := by
  exact localRoutes_agree_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree

/-- **Localized flags** (`localFlags_agree`). Under the primary inputs the flags
`M < localZ` agree on the window: the cuts move by the baseline and wall renumberings, baseline
costs, cut gauges and residual arms are invariant, and the slot link agrees by
`localCrossing_agree`. -/
theorem localFlags_agree_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree) :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (M : ℝ) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ), PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      ∀ j ∈ Icc s₀ s₁, (carrierFlag I (localZ hPF hp hMoment hμ I) M o ω' j ↔
        carrierFlag I (localZ hPF hp hMoment hμ I) M o ω j) := by
  intro S I hI M o ω ω' s₀ s₁ hP
  exact Proofs.PilotWindow.localFlags_agree_of hPF hp hMoment hμ I hI M o ω ω' s₀ s₁
    (fun w j row d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      (h0 hPF hp hMoment hμ S I hI w j row ω ω' d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8).1) hP

/-- Proof of `localFlags_agree`. -/
theorem localFlags_agree :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (M : ℝ) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ), PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      ∀ j ∈ Icc s₀ s₁, (carrierFlag I (localZ hPF hp hMoment hμ I) M o ω' j ↔
        carrierFlag I (localZ hPF hp hMoment hμ I) M o ω j) := by
  exact localFlags_agree_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree

/-- **Vertices and localized primary walks** (`localPrimary_agree`). Under the primary
inputs the bounded primary vertices and the localized primary walks agree on the window (the
total cut, vertex and crossing with local fallbacks; the selected link by `localCrossing_agree`; the
tie rule on the slot box). -/
theorem localPrimary_agree_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree) :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ), PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      (∀ j ∈ Icc s₀ s₁, (localPieces hPF hp hMoment hμ I o ω).vertex j = (localPieces hPF hp hMoment hμ I o ω').vertex j) ∧
      (∀ j ∈ Icc s₀ s₁, WalkShift ((localPieces hPF hp hMoment hμ I o ω).primary j)
        ((localPieces hPF hp hMoment hμ I o ω').primary j) 0) := by
  intro S I hI o ω ω' s₀ s₁ hP
  exact Proofs.PilotWindow.localPrimary_agree_of I hPF hp hMoment hμ hI o ω ω' s₀ s₁
    (fun w j row d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      (h0 hPF hp hMoment hμ S I hI w j row ω ω' d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8).2) hP

/-- Proof of `localPrimary_agree`. -/
theorem localPrimary_agree :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ), PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      (∀ j ∈ Icc s₀ s₁, (localPieces hPF hp hMoment hμ I o ω).vertex j = (localPieces hPF hp hMoment hμ I o ω').vertex j) ∧
      (∀ j ∈ Icc s₀ s₁, WalkShift ((localPieces hPF hp hMoment hμ I o ω).primary j)
        ((localPieces hPF hp hMoment hμ I o ω').primary j) 0) := by
  exact localPrimary_agree_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree

/-- **Localized tests** (`localTests_agree`). Under the window inputs the localized
transition charges agree (chains by `localCrossing_agree`, seams and meetings under renumberings,
spare cuts and gauges), and the arrivals and departures exist together (`localRoutes_agree`, with
the vertices of `localPrimary_agree`). -/
theorem localTests_agree_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree)
    (h1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localRoutes_agree)
    (_h2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localPrimary_agree) :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ),
      PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ → TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
        (∀ j ∈ Icc s₀ s₁, localIncomingTest hPF hp hMoment hμ I o ω' j ↔ localIncomingTest hPF hp hMoment hμ I o ω j) ∧
        (∀ j ∈ Icc s₀ s₁, localOutgoingTest hPF hp hMoment hμ I o ω' j ↔ localOutgoingTest hPF hp hMoment hμ I o ω j) := by
  intro S I hI o ω ω' s₀ s₁ hP hT hS
  -- `localPrimary_agree` gives the slot vertices on `s₀ … s₁` only, and the last departure also needs
  -- `s₁ + 1`; the vertices are taken from the inputs directly (`primaryVertex_val_eq`).
  exact Proofs.PilotWindow.localTests_agree_of hPF hp hMoment hμ I hI o ω ω' s₀ s₁
    (fun w j row d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      (h0 hPF hp hMoment hμ S I hI w j row ω ω' d₀ d₁ a0 a1 a2 a3 a4 a5 a6 a7 a8).1)
    (h1 hPF hp hMoment hμ S I hI o ω ω' s₀ s₁ hP hT hS) hP hT hS

/-- Proof of `localTests_agree`. -/
theorem localTests_agree :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ),
      PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ → TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
        (∀ j ∈ Icc s₀ s₁, localIncomingTest hPF hp hMoment hμ I o ω' j ↔ localIncomingTest hPF hp hMoment hμ I o ω j) ∧
        (∀ j ∈ Icc s₀ s₁, localOutgoingTest hPF hp hMoment hμ I o ω' j ↔ localOutgoingTest hPF hp hMoment hμ I o ω j) := by
  exact localTests_agree_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localCrossing_agree @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localRoutes_agree @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localPrimary_agree

/-- **Spare road and transition records** (`localTransitions_agree`). Under the
window inputs the spare road agrees on an occurrence window `[q₀, q₁]` up to one renumbering `d`, and
the incoming and outgoing records agree with occurrences renumbered by the same `d`
(`localRoutes_agree`, `localPrimary_agree`). -/
theorem localTransitions_agree_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localRoutes_agree)
    (_h1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localPrimary_agree) :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ),
      PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ → TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
        ∃ q₀ q₁ d : ℤ,
          (∀ q ∈ Icc q₀ q₁, (localPieces hPF hp hMoment hμ I o ω).spare.1.1 q =
            (localPieces hPF hp hMoment hμ I o ω').spare.1.1 (q + d)) ∧
          (∀ j ∈ Icc s₀ s₁,
            ∀ (h : localIncomingTest hPF hp hMoment hμ I o ω j) (h' : localIncomingTest hPF hp hMoment hμ I o ω' j),
              ((localPieces hPF hp hMoment hμ I o ω').incoming j h').occurrence =
                  ((localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence + d ∧
                ((localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence ∈ Icc q₀ q₁ ∧
                WalkShift ((localPieces hPF hp hMoment hμ I o ω).incoming j h).path
                  ((localPieces hPF hp hMoment hμ I o ω').incoming j h').path 0) ∧
          (∀ j ∈ Icc s₀ s₁,
            ∀ (h : localOutgoingTest hPF hp hMoment hμ I o ω j) (h' : localOutgoingTest hPF hp hMoment hμ I o ω' j),
              ((localPieces hPF hp hMoment hμ I o ω').outgoing j h').occurrence =
                  ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence + d ∧
                ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence ∈ Icc q₀ q₁ ∧
                WalkShift ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix
                  ((localPieces hPF hp hMoment hμ I o ω').outgoing j h').suffix 0) := by
  intro S I hI o ω ω' s₀ s₁ hP hT hS
  -- Both tests are hypotheses here, so the slot vertices of `localPrimary_agree` are not needed.
  exact Proofs.PilotWindow.localTransitions_agree_of hPF hp hMoment hμ I hI o ω ω' s₀ s₁
    (h0 hPF hp hMoment hμ S I hI o ω ω' s₀ s₁ hP hT hS)

/-- Proof of `localTransitions_agree`. -/
theorem localTransitions_agree :
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
    ∀ (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ),
      PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ → TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
      SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ →
        ∃ q₀ q₁ d : ℤ,
          (∀ q ∈ Icc q₀ q₁, (localPieces hPF hp hMoment hμ I o ω).spare.1.1 q =
            (localPieces hPF hp hMoment hμ I o ω').spare.1.1 (q + d)) ∧
          (∀ j ∈ Icc s₀ s₁,
            ∀ (h : localIncomingTest hPF hp hMoment hμ I o ω j) (h' : localIncomingTest hPF hp hMoment hμ I o ω' j),
              ((localPieces hPF hp hMoment hμ I o ω').incoming j h').occurrence =
                  ((localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence + d ∧
                ((localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence ∈ Icc q₀ q₁ ∧
                WalkShift ((localPieces hPF hp hMoment hμ I o ω).incoming j h).path
                  ((localPieces hPF hp hMoment hμ I o ω').incoming j h').path 0) ∧
          (∀ j ∈ Icc s₀ s₁,
            ∀ (h : localOutgoingTest hPF hp hMoment hμ I o ω j) (h' : localOutgoingTest hPF hp hMoment hμ I o ω' j),
              ((localPieces hPF hp hMoment hμ I o ω').outgoing j h').occurrence =
                  ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence + d ∧
                ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence ∈ Icc q₀ q₁ ∧
                WalkShift ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix
                  ((localPieces hPF hp hMoment hμ I o ω').outgoing j h').suffix 0) := by
  exact localTransitions_agree_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localRoutes_agree @AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts.localPrimary_agree

/-- **`localPiecesAgree` from its parts**: the statement of `Closure.Output.localPiecesAgree`, with
the maximum of the three tube radii and the window `[slotLow R a, slotHigh R b]`. -/
theorem localPiecesAgree_of_parts : ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (M : ℝ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        ∃ s₀ s₁ q₀ q₁ d : ℤ, ((s₀ + maskRadius R + spanBound R : ℤ) : ℝ) < a ∧
          b < ((s₁ - maskRadius R - 2 * spanBound R : ℤ) : ℝ) ∧
          (∀ j ∈ Icc s₀ s₁, carrierFlag I (localZ hPF hp hMoment hμ I) M o ω' j ↔
            carrierFlag I (localZ hPF hp hMoment hμ I) M o ω j) ∧
          PiecesAgreeOffsetOn (localPieces hPF hp hMoment hμ I o ω)
            (localPieces hPF hp hMoment hμ I o ω') s₀ s₁ q₀ q₁ d := by
  obtain ⟨Re, he⟩ := tube_primaryInputs hPF hp hMoment hμ
  obtain ⟨Rf, hf⟩ := tube_transitionInputs hPF hp hMoment hμ
  obtain ⟨Rg, hg⟩ := tube_spareInputs hPF hp hMoment hμ
  refine ⟨fun H R => max (Re H R) (max (Rf H R) (Rg H R)), ?_⟩
  intro S I hI R M o L hL a b hab ω ω' hω
  have hLe : Re I.plan.H R ≤ L := (le_max_left _ _).trans hL
  have hLf : Rf I.plan.H R ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLg : Rg I.plan.H R ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hP := he S I hI R o L hLe a b hab ω ω' hω
  have hT := hf S I hI R o L hLf a b hab ω ω' hω
  have hS := hg S I hI R o L hLg a b hab ω ω' hω
  obtain ⟨hUm, hUp⟩ := localTests_agree hPF hp hMoment hμ S I hI o ω ω' _ _ hP hT hS
  obtain ⟨hv, hpr⟩ := localPrimary_agree hPF hp hMoment hμ S I hI o ω ω' _ _ hP
  obtain ⟨q₀, q₁, d, hsp, hin, hout⟩ := localTransitions_agree hPF hp hMoment hμ S I hI o ω ω' _ _ hP hT hS
  refine ⟨slotLow R a, slotHigh R b, q₀, q₁, d, ?_, ?_,
    localFlags_agree hPF hp hMoment hμ S I hI M o ω ω' _ _ hP, ⟨hUm, hUp, hv, hpr, hsp, hin, hout⟩⟩
  · have he : slotLow R a + maskRadius R + spanBound R = ⌊a⌋ - 1 := by
      unfold slotLow
      ring
    rw [he]
    push_cast
    linarith [Int.floor_le a]
  · have he : slotHigh R b - maskRadius R - 2 * spanBound R = ⌈b⌉ + 1 := by
      unfold slotHigh
      ring
    rw [he]
    push_cast
    linarith [Int.le_ceil b]

end AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts
