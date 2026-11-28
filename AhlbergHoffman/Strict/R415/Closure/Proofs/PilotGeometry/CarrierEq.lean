/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LocalFields
import Mathlib.Tactic

/-! # The localized output record is the current one where the read edges lie in their boxes

Both records are one construction (`carrierOf`) applied to their flags, transition values,
primary paths, arrivals and departures. The selected links agree because every crossing cost
agrees (`localCost_eq`), the tie rule agrees because a lattice walk's cost reads only its own
edges (`walkCost_congr`), and the transition routes agree because, in addition, the local meetings
are the canonical ones where the windows meet.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Deterministic.Slots AhlbergHoffman.Strict.R415.Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Walk costs -/

/-- The cost of a lattice walk reads the environment only on its own edges. -/
theorem walkCost_congr {env₁ env₂ : Config} {x y : ℤ × ℤ} (γ : grid.Walk x y)
    (h : ∀ e ∈ Closure.candidateEdges γ, env₁ e = env₂ e) :
    walkCost env₁ γ = walkCost env₂ γ := by
  unfold walkCost
  congr 1
  refine List.map_congr_left fun t ht => h _ ?_
  obtain ⟨k, hk, h1, h2⟩ := exists_getVert_of_dart γ t ht
  refine ⟨⟨k, hk⟩, ?_⟩
  show t.edge = s(γ.getVert k, γ.getVert (k + 1))
  rw [← h1, ← h2]
  rfl

theorem transitionStart_zero (i : ℤ) : transitionStart 0 i = i := by
  simp [transitionStart]

theorem transitionStart_one (i : ℤ) : transitionStart 1 i = i - 63 := by
  simp [transitionStart]

/-! ### One construction for both output records -/

section Generic

variable (R : ℕ) (hR : 64 ≤ R)

/-- The bundled output record built, exactly as `Output.carrier`, from a flag, the transition values
of the two sides, the primary paths, the arrivals and the departures. -/
def carrierOf (I : Run P p S) (o : Fin 2) (ω : I.Ω) (flag : ℤ → Prop) (T₀ T₁ : ℤ → ℝ)
    (prim : ∀ i, grid.Walk (Closure.Output.primaryVertex I o i ω).val
      (Closure.Output.primaryVertex I o (i + 1) ω).val)
    (arr : ∀ k, Option (SpareArrival (spareRoad I o ω) (Closure.Output.primaryVertex I o k ω).val
      (cutParameter (spareRoad I o ω) ((k + transitionLength : ℤ) : ℝ))))
    (dep : ∀ j, Option (SpareDeparture (spareRoad I o ω)
      (cutParameter (spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ))
      (Closure.Output.primaryVertex I o (j + 1) ω).val)) :
    Recipes.Output.BundledCarrier R hR :=
  let inT : ℤ → Prop := fun k => |T₀ k| ≤ I.plan.Kδ ∧ (arr k).isSome
  let outT : ℤ → Prop := fun j => |T₁ j| ≤ I.plan.Kδ ∧ (dep j).isSome
  let pcs : ReplacementPieces inT outT transitionLength :=
    { vertex := fun i => (Closure.Output.primaryVertex I o i ω).val
      primary := prim
      spare := spareRoad I o ω
      incoming := fun i hi => (arr i).get hi.2
      outgoing := fun i hi => (dep i).get hi.2 }
  let ch := Recipes.Output.outputChainOf R hR (F := flag) pcs
    (Closure.Output.primaryVertex_injective I o ω)
  let pt := Recipes.Output.outputPartition R flag inT outT
  { flag := flag
    incomingTest := inT
    outgoingTest := outT
    carrier :=
      { pieces := pcs
        injective := Closure.Output.primaryVertex_injective I o ω
        clock := fun k => Recipes.Output.blockClock (Recipes.Output.horizontal I o ch)
          (ch.starts k) (ch.starts (k + 1)) (pt.boundary k : ℝ) (pt.boundary (k + 1) : ℝ)
        clock_start := fun k => Recipes.Output.blockClock_start _ _ _ _ _
        clock_end := fun k => Recipes.Output.blockClock_end _ (ch.starts_strictMono (by omega)) _ _
        clock_mono := fun k => Recipes.Output.monotoneOn_blockClock _
          (ch.starts_strictMono (by omega))
          (by exact_mod_cast (pt.boundary_strictMono (by omega : k < k + 1)).le) } }

end Generic

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem carrier_eq_carrierOf (R : ℕ) (hR : 64 ≤ R) (I : Run P p S) (M : ℝ) (o : Fin 2)
    (ω : I.Ω) :
    Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω =
      carrierOf R hR I o ω
        (Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω)
        (fun k => transition hPF hp hMoment hμ I o 0 k ω)
        (fun j => transition hPF hp hMoment hμ I o 1 j ω)
        (fun i => Closure.Output.primaryPath hPF hp hMoment hμ I o i ω)
        (fun k => Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω)
        (fun j => Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω) :=
  rfl

theorem localCarrier_eq_carrierOf (R : ℕ) (hR : 64 ≤ R) (I : Run P p S) (M : ℝ) (o : Fin 2)
    (ω : I.Ω) :
    Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω =
      carrierOf R hR I o ω
        (Recipes.Output.carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω)
        (fun k => localTransition hPF hp hMoment hμ I o 0 k ω)
        (fun j => localTransition hPF hp hMoment hμ I o 1 j ω)
        (fun i => Closure.Output.localPrimaryPath hPF hp hMoment hμ I o i ω)
        (fun k => Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω)
        (fun j => Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω) :=
  rfl

/-! ### Selected links -/

theorem localVertexCost_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hbox : Closure.linkCostEdges I w j row ω ⊆ linkBox I w j row) :
    Closure.Output.localVertexCost hPF hp hMoment hμ I w j row ω =
      Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω := by
  funext κ
  unfold Closure.Output.localVertexCost Closure.Output.vertexCost
  split_ifs with h
  · exact localCost_eq hPF hp hMoment hμ I w j row ω hbox _
  · rfl

theorem localSelectedLink_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hbox : Closure.linkCostEdges I w j row ω ⊆ linkBox I w j row) :
    Closure.Output.localSelectedLink hPF hp hMoment hμ I w j row ω =
      Closure.Output.selectedLink hPF hp hMoment hμ I w j row ω := by
  unfold Closure.Output.localSelectedLink Closure.Output.selectedLink
    Closure.Output.localSelectedCode Closure.Output.selectedCode
  rw [localVertexCost_eq hPF hp hMoment hμ I w j row ω hbox]

theorem localTChain_eq (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω)
    (hlink : ∀ (J : ℤ) (y : ℝ), Closure.Output.localTLink hPF hp hMoment hμ I o side i J y ω =
      Closure.Output.tLink hPF hp hMoment hμ I o side i J y ω) :
    ∀ m, Closure.Output.localTChain hPF hp hMoment hμ I o side i k row ω m =
      Closure.Output.tChain hPF hp hMoment hμ I o side i k row ω m
  | 0 => by simp only [Closure.Output.localTChain, Closure.Output.tChain, hlink]
  | m + 1 => by
    simp only [Closure.Output.localTChain, Closure.Output.tChain, hlink,
      localTChain_eq I o side i k row ω hlink m]

/-! ### Routes, arrivals and departures -/

theorem localIncomingRoute_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece)
    (h1 : localTransitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω =
      transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω)
    (h2 : localTransitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω =
      transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω) :
    Closure.Output.localIncomingRoute hPF hp hMoment hμ I o i ω =
      Closure.Output.incomingRoute hPF hp hMoment hμ I o i ω := by
  have hlink : ∀ (J : ℤ) (y : ℝ), Closure.Output.localTLink hPF hp hMoment hμ I o 0 i J y ω =
      Closure.Output.tLink hPF hp hMoment hμ I o 0 i J y ω := fun J y =>
    localSelectedLink_eq hPF hp hMoment hμ I (transitionKey I o 0 i) J y ω
      (hbox (.link (transitionKey I o 0 i) J y))
  simp only [Closure.Output.localIncomingRoute, Closure.Output.incomingRoute, h1, h2,
    localTChain_eq hPF hp hMoment hμ I o 0 i i (transitionRow I 0 i) ω hlink]

theorem localOutgoingRoute_eq (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece)
    (h1 : localTransitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j - 63 + 1) ω =
      transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I) (j - 63 + 1) ω)
    (h2 : localTransitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω =
      transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω) :
    Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω =
      Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω := by
  have hlink : ∀ (J : ℤ) (y : ℝ), Closure.Output.localTLink hPF hp hMoment hμ I o 1 j J y ω =
      Closure.Output.tLink hPF hp hMoment hμ I o 1 j J y ω := fun J y =>
    localSelectedLink_eq hPF hp hMoment hμ I (transitionKey I o 1 j) J y ω
      (hbox (.link (transitionKey I o 1 j) J y))
  simp only [Closure.Output.localOutgoingRoute, Closure.Output.outgoingRoute, h1, h2,
    localTChain_eq hPF hp hMoment hμ I o 1 j (j - 63) (transitionRow I 1 j) ω hlink]

/-! ### The primary paths -/

theorem localSelectedPrimary_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece) :
    Closure.Output.localSelectedPrimary hPF hp hMoment hμ I o i ω =
      Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω := by
  have hslot : Closure.slotCostEdges hPF hp hMoment hμ I o i ω ⊆ slotBox I (primaryKey o) i :=
    hbox (.slot o i)
  have hroute : Closure.Output.localPrimaryRoute hPF hp hMoment hμ I o i ω =
      Closure.Output.primaryRoute hPF hp hMoment hμ I o i ω :=
    localSelectedLink_eq hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω
      (hbox (.link (primaryKey o) i (Recipes.Primary.primaryRow I i)))
  have hcross : Closure.Output.localCrossingPiece hPF hp hMoment hμ I o i ω =
      Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω := by
    unfold Closure.Output.localCrossingPiece Closure.Output.crossingPiece
    rw [hroute]
  have hag := masked_agree I (primaryKey o) ω hslot
  have hB : walkCost (maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω)
      (Closure.Output.baselinePiece I o i ω) =
      walkCost (primaryEnvironment I o ω) (Closure.Output.baselinePiece I o i ω) :=
    walkCost_congr _ fun e he => hag e (Or.inl (Or.inl (Or.inr he)))
  have hL : walkCost (maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω)
      (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω) =
      walkCost (primaryEnvironment I o ω) (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω) :=
    walkCost_congr _ fun e he => hag e (Or.inl (Or.inr he))
  unfold Closure.Output.localSelectedPrimary Closure.Output.selectedPrimary
  rw [hcross, hB, hL]

theorem localPrimaryPath_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece) :
    Closure.Output.localPrimaryPath hPF hp hMoment hμ I o i ω =
      Closure.Output.primaryPath hPF hp hMoment hμ I o i ω := by
  unfold Closure.Output.localPrimaryPath Closure.Output.primaryPath
  congr 1
  funext j
  rw [localSelectedPrimary_eq hPF hp hMoment hμ I o j ω hbox]

/-! ### The output records -/

/-- **The localized output record is the current one** when every cost piece reads only edges of its
box, the localized slot minima and transitions are the current ones, and the transition meetings
exist (the unfolded `TransitionHit`). -/
theorem localCarrier_eq (R : ℕ) (hR : 64 ≤ R) (I : Run P p S) (ω : I.Ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece)
    (hZ : ∀ (o : Fin 2) (i : ℤ), localPrimaryMinimum hPF hp hMoment hμ I o i ω =
      primaryMinimum hPF hp hMoment hμ I o i ω)
    (hT : ∀ (o side : Fin 2) (i : ℤ), localTransition hPF hp hMoment hμ I o side i ω =
      transition hPF hp hMoment hμ I o side i ω)
    (hfirst : ∀ (o side : Fin 2) (i : ℤ), ∃ a b, P1.windowMeeting
      (((transitionStart side i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω -
        Recipes.Primary.heightRadius I)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω +
        Recipes.Primary.heightRadius I)
      (if side = 0 then baselineRoad I o ω else spareRoad I o ω,
        Links.wall I (transitionKey I o side i) (transitionStart side i + 1) ω) a b)
    (hlast : ∀ (o side : Fin 2) (i : ℤ), ∃ a b, P1.windowMeeting
      (((transitionStart side i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω -
        Recipes.Primary.heightRadius I)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω +
        Recipes.Primary.heightRadius I)
      (if side = 0 then spareRoad I o ω else baselineRoad I o ω,
        Links.wall I (transitionKey I o side i) (transitionStart side i + 63) ω) a b)
    (M : ℝ) (o : Fin 2) :
    Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω =
      Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hin (i : ℤ) : Closure.Output.localIncomingArrival hPF hp hMoment hμ I o i ω =
      Closure.Output.incomingArrival hPF hp hMoment hμ I o i ω := by
    have h1 := hfirst o 0 i
    have h2 := hlast o 0 i
    rw [transitionStart_zero] at h1 h2
    simp only [↓reduceIte] at h1 h2
    have hr := localIncomingRoute_eq hPF hp hMoment hμ I o i ω hbox
      (transitionMeeting_spec I o 0 i (baselineRoad I o ω) 0 (i + 1) ω h1).1
      (transitionMeeting_spec I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω
        h2).1
    unfold Closure.Output.localIncomingArrival Closure.Output.incomingArrival
    rw [hr]
  have hout (j : ℤ) : Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω =
      Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω := by
    have h1 := hfirst o 1 j
    have h2 := hlast o 1 j
    rw [transitionStart_one] at h1 h2
    simp only [h10, ↓reduceIte] at h1 h2
    have hr := localOutgoingRoute_eq hPF hp hMoment hμ I o j ω hbox
      (transitionMeeting_spec I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j - 63 + 1) ω h1).1
      (transitionMeeting_spec I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω h2).1
    unfold Closure.Output.localOutgoingDeparture Closure.Output.outgoingDeparture
    rw [hr]
  have eF : Recipes.Output.carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω =
      Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω := by
    funext j
    simp only [Recipes.Output.carrierFlag, Closure.Output.localZ, Closure.Output.alignedZ, hZ]
  have e0 : (fun k => localTransition hPF hp hMoment hμ I o 0 k ω) =
      fun k => transition hPF hp hMoment hμ I o 0 k ω := funext fun k => hT o 0 k
  have e1 : (fun j => localTransition hPF hp hMoment hμ I o 1 j ω) =
      fun j => transition hPF hp hMoment hμ I o 1 j ω := funext fun j => hT o 1 j
  have eP : (fun i => Closure.Output.localPrimaryPath hPF hp hMoment hμ I o i ω) =
      fun i => Closure.Output.primaryPath hPF hp hMoment hμ I o i ω :=
    funext fun i => localPrimaryPath_eq hPF hp hMoment hμ I o i ω hbox
  have eA : (fun k => Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω) =
      fun k => Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω := funext hin
  have eD : (fun j => Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω) =
      fun j => Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω := funext hout
  rw [localCarrier_eq_carrierOf, carrier_eq_carrierOf, eF, e0, e1, eP, eA, eD]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
