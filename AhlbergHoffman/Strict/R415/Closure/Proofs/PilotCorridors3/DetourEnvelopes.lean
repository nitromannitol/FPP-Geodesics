/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.RouteWalks
import Mathlib.Tactic

/-! # Envelope bounds of the entry and exit terms

On the tracking event, each entry (exit) term is at most the normalized corrected cost of an
exterior walk along roads (`detour_le_walk`): from the south-west portal along a corridor to the
incoming road, then along it to the exterior vertex (and symmetrically from the exterior vertex to
the north-east portal). Every vertex of the corridor portion lies near a corridor column or row, and
every vertex of the test-road portion lies in the corridor cell below (above) the site's halo band
(`avoids_col`, `avoids_row`, `avoids_below`, `avoids_above`). The corrected cost splits into two
road portions, bounded by unit-window chains of envelopes, and at most two switches at meetings,
bounded by the envelopes of their cells.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- **A comparison road meets a wall** in their `±4` windows, at a tracked sample. -/
theorem road_meet (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x) (kA jB : ℤ) :
    ∃ a b, P1.windowMeeting ((jB : ℝ) - 4) ((jB : ℝ) + 4)
      ((kA : ℝ) - PilotCorridors.wallFraction I o π jB - 4)
      ((kA : ℝ) - PilotCorridors.wallFraction I o π jB + 4)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π x), RealizedAccess.road I o ⟨1, jB⟩ (withPhases I π x)) a b := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hs1 : Recipes.Primary.slope I < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hδ : (1 + Recipes.Primary.slope I) * (8 * (Recipes.Primary.slope I / 1000)) ≤ 4 := by
    nlinarith
  obtain ⟨a, b, hab⟩ := (Deterministic.Slots.spareMeetings_of_sourceTracking
    (Recipes.Primary.geometry I o) (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π x))
    (fun j => PilotCorridors.phasedWall I o π j x) (I.n : ℝ) (Recipes.Primary.slope I / 1000)
    (kA : ℝ) hn (fun j => (j : ℝ) * Recipes.Primary.slope I + PilotCorridors.wallFraction I o π j)
    (hA kA) hW).nonempty jB
  rw [Recipes.Primary.geometry_s_real, abs_of_nonneg hs0] at hab
  refine ⟨a, b, ?_⟩
  rw [PilotCorridors.road_wall_withPhases]
  exact PilotCorridors.windowMeeting_mono hab (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- The exterior clock and the incoming index of a source type whose incoming road is a
comparison road, relative to the site. -/
theorem entry_comp_bounds (D : AccessDesign) (I : Run P p S) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hf : (Closure.sourceType I.plan.g o Q i).incoming.family = 0) :
    aH I o * ((PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) + bH I o * ((((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) = ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) - armK D I * (aH I o + bH I o) ∧
      |(PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)| ≤ armM D I o Q ∧ |(((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)| ≤ armM D I o Q := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabLow I o Q i
  have hc0 := abs_testInt_le Q (i.1 0)
  have hc1 := abs_testInt_le Q (i.1 1)
  have hδ0 : (0 : ℝ) ≤ ((i.2 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 2)
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).family = 0 := hf
  have hf0 : i.2 0 = 0 := hf
  have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) = (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) := by
    simp only [shiftLabel, Closure.sourceType, hf0, ↓reduceIte, Int.cast_add, Int.cast_natCast]
  have hu := exteriorClock_comparison D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hf' ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) π x
  rw [hidx] at hu
  obtain ⟨-, r2, r3⟩ := entry_real (p := aH I o) (q := bH I o) (ρ := rhoH I o) (K := armK D I)
    (Q := Q) (cα := Closure.testInt Q (i.1 0)) (cτ := Closure.testInt Q (i.1 1))
    (δ := ((i.2 2 : ℕ) : ℝ)) (s := (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) (slab := ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ))
    (α := (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) (τ := (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ))
    ha hb hρa hba hK hc0 hc1 hδ0 hδ1 hs1 hs2 (by linear_combination hu) (by simp) (by linarith)
    (by linarith)
  have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
  refine ⟨?_, by rw [hMd]; exact r2, ?_⟩
  · rw [hidx]; linear_combination hu
  · rw [hidx, hMd]
    have := r3
    rw [show (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) =
      (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) by ring]
    exact r3

/-- The exterior clock and the incoming index of a source type whose incoming road is a wall. -/
theorem entry_wall_bounds (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hf : (Closure.sourceType I.plan.g o Q i).incoming.family = 1) :
    bH I o * ((PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) + aH I o * ((((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) =
        ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) - armK D I * (aH I o + bH I o) ∧
      |(PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)| ≤ armM D I o Q ∧ |(((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)| ≤ armM D I o Q := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabLow I o Q i
  have hc0 := abs_testInt_le Q (i.1 0)
  have hc1 := abs_testInt_le Q (i.1 1)
  have hδ0 : (0 : ℝ) ≤ ((i.2 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 2)
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).family = 1 := hf
  have hf1 : i.2 0 = 1 := hf
  have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) = (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) := by
    simp only [shiftLabel, Closure.sourceType, hf1, one_ne_zero, ↓reduceIte, Int.cast_add,
      Int.cast_natCast]
  have hu := exteriorClock_wall D I hdiv o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hf' ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) π x
  rw [hidx] at hu
  obtain ⟨-, r2, r3⟩ := entry_real (p := bH I o) (q := aH I o) (ρ := rhoH I o) (K := armK D I)
    (Q := Q) (cα := Closure.testInt Q (i.1 1)) (cτ := Closure.testInt Q (i.1 0))
    (δ := ((i.2 2 : ℕ) : ℝ)) (s := (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) (slab := ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ))
    (α := (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) (τ := (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ))
    hb ha hρb hab hK hc1 hc0 hδ0 hδ1 (by linarith) (by linarith) (by linear_combination hu)
    (by simp) (by linarith) (by linarith)
  have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
  refine ⟨?_, by rw [hMd]; exact r2, ?_⟩
  · rw [hidx]; linear_combination hu
  · rw [hidx, hMd]
    rw [show (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) =
      (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) by ring]
    exact r3

/-- The exterior clock and the outgoing index of a source type whose outgoing road is a
comparison road. -/
theorem exit_comp_bounds (D : AccessDesign) (I : Run P p S) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hf : (Closure.sourceType I.plan.g o Q i).outgoing.family = 0) :
    aH I o * ((PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) + bH I o * ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) =
        ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) + armK D I * (aH I o + bH I o) ∧
      |(PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)| ≤ armM D I o Q ∧ |(((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)| ≤ armM D I o Q := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabHigh I o Q i
  have hc0 := abs_testInt_le Q (i.1 2)
  have hc1 := abs_testInt_le Q (i.1 3)
  have hδ0 : (0 : ℝ) ≤ ((i.2 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 3)
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).family = 0 := hf
  have hf0 : i.2 1 = 0 := hf
  have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) = (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) := by
    simp only [shiftLabel, Closure.sourceType, hf0, ↓reduceIte, Int.cast_add, Int.cast_natCast]
  have hu := exteriorClock_comparison D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hf' ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) π x
  rw [hidx] at hu
  obtain ⟨-, r2, r3⟩ := exit_real (p := aH I o) (q := bH I o) (ρ := rhoH I o) (K := armK D I)
    (Q := Q) (cα := Closure.testInt Q (i.1 2)) (cτ := Closure.testInt Q (i.1 3))
    (δ := ((i.2 3 : ℕ) : ℝ)) (s := (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) (slab := ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ))
    (α := (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) (τ := (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ))
    ha hb hρa hba hK hc0 hc1 hδ0 hδ1 hs1 hs2 (by linear_combination hu) (by simp) (by linarith)
    (by linarith)
  have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
  refine ⟨?_, by rw [hMd]; exact r2, ?_⟩
  · rw [hidx]; linear_combination hu
  · rw [hidx, hMd]
    rw [show (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) =
      (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) by ring]
    exact r3

/-- The exterior clock and the outgoing index of a source type whose outgoing road is a wall. -/
theorem exit_wall_bounds (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hf : (Closure.sourceType I.plan.g o Q i).outgoing.family = 1) :
    bH I o * ((PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) + aH I o * ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) =
        ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) + armK D I * (aH I o + bH I o) ∧
      |(PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)| ≤ armM D I o Q ∧ |(((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)| ≤ armM D I o Q := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabHigh I o Q i
  have hc0 := abs_testInt_le Q (i.1 2)
  have hc1 := abs_testInt_le Q (i.1 3)
  have hδ0 : (0 : ℝ) ≤ ((i.2 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 3)
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).family = 1 := hf
  have hf1 : i.2 1 = 1 := hf
  have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) = (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) := by
    simp only [shiftLabel, Closure.sourceType, hf1, one_ne_zero, ↓reduceIte, Int.cast_add,
      Int.cast_natCast]
  have hu := exteriorClock_wall D I hdiv o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hf' ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) π x
  rw [hidx] at hu
  obtain ⟨-, r2, r3⟩ := exit_real (p := bH I o) (q := aH I o) (ρ := rhoH I o) (K := armK D I)
    (Q := Q) (cα := Closure.testInt Q (i.1 3)) (cτ := Closure.testInt Q (i.1 2))
    (δ := ((i.2 3 : ℕ) : ℝ)) (s := (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) (slab := ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ))
    (α := (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x)) - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) (τ := (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ))
    hb ha hρb hab hK hc1 hc0 hδ0 hδ1 (by linarith) (by linarith) (by linear_combination hu)
    (by simp) (by linarith) (by linarith)
  have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
  refine ⟨?_, by rw [hMd]; exact r2, ?_⟩
  · rw [hidx]; linear_combination hu
  · rw [hidx, hMd]
    rw [show (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) =
      (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) by ring]
    exact r3

/-- A shifted index: a coordinate within `1/2000` of a corridor index lies within `2` of it. -/
theorem abs_shift_le {c k z h s : ℝ} (hc : |c - k| ≤ 1 / 2000) (hk : k = z + s * h) :
    |c - (z + s * h)| ≤ 2 :=
  hk ▸ hc.trans (by norm_num)

/-- Arithmetic of a test-road vertex below the halo band (entry through a wall). -/
theorem below_conds {a b z1 z2 h M R K mg S c0 c1 k s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsp : M + R + 20 ≤ h) (hR : 0 ≤ R) (hK : mg + 2100 ≤ K)
    (p0 : |c0 - k| ≤ 1 / 2000) (p1 : |c1 - s| ≤ 1 / 2000)
    (hs1 : z2 - h - 5 ≤ s) (hs2 : s ≤ t) (hk : |k - z1| ≤ M) (ht : |t - z2| ≤ M)
    (hlev : b * (t - z2) + a * (k - z1) = S - K * (a + b)) :
    (z1 - h - 6 ≤ c0 ∧ c0 ≤ z1 + h - 10) ∧ (z2 - h - 6 ≤ c1 ∧ c1 ≤ z2 + h - 10) ∧
      a * (c0 - z1) + b * (c1 - z2) < S - (mg + 4) * (a + b) := by
  rw [abs_le] at p0 p1 hk ht
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have l1 : a * (c0 - z1) ≤ a * (k + 1 / 2000 - z1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have l2 : b * (c1 - z2) ≤ b * (t + 1 / 2000 - z2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb.le
  have l3 : 0 < (a + b) * (K - mg - 4 - 1 / 2000) := mul_pos (by linarith) (by linarith)
  linarith

/-- Arithmetic of a vertex of an outgoing comparison road above the halo band. -/
theorem above_conds_comp {a b z1 z2 h M R K mg S c0 c1 k s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsp : M + R + 20 ≤ h) (hR : 0 ≤ R) (hK : mg + 2100 ≤ K)
    (p0 : |c0 - s| ≤ 1 / 2000) (p1 : |c1 - k| ≤ 1 / 2000)
    (hs1 : t ≤ s) (hs2 : s ≤ z1 + h + 5) (hk : |k - z2| ≤ M) (ht : |t - z1| ≤ M)
    (hlev : a * (t - z1) + b * (k - z2) = S + K * (a + b)) :
    (z1 - h + 10 ≤ c0 ∧ c0 ≤ z1 + h + 6) ∧ (z2 - h + 10 ≤ c1 ∧ c1 ≤ z2 + h + 6) ∧
      S + (mg + 5) * (a + b) ≤ a * (c0 - z1) + b * (c1 - z2) := by
  rw [abs_le] at p0 p1 hk ht
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have l1 : a * (t - 1 / 2000 - z1) ≤ a * (c0 - z1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have l2 : b * (k - 1 / 2000 - z2) ≤ b * (c1 - z2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb.le
  have l3 : 0 ≤ (a + b) * (K - mg - 5 - 1 / 2000) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Arithmetic of a vertex of an outgoing wall above the halo band. -/
theorem above_conds_wall {a b z1 z2 h M R K mg S c0 c1 k s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsp : M + R + 20 ≤ h) (hR : 0 ≤ R) (hK : mg + 2100 ≤ K)
    (p0 : |c0 - k| ≤ 1 / 2000) (p1 : |c1 - s| ≤ 1 / 2000)
    (hs1 : t ≤ s) (hs2 : s ≤ z2 + h + 5) (hk : |k - z1| ≤ M) (ht : |t - z2| ≤ M)
    (hlev : b * (t - z2) + a * (k - z1) = S + K * (a + b)) :
    (z1 - h + 10 ≤ c0 ∧ c0 ≤ z1 + h + 6) ∧ (z2 - h + 10 ≤ c1 ∧ c1 ≤ z2 + h + 6) ∧
      S + (mg + 5) * (a + b) ≤ a * (c0 - z1) + b * (c1 - z2) := by
  rw [abs_le] at p0 p1 hk ht
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have l1 : a * (k - 1 / 2000 - z1) ≤ a * (c0 - z1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have l2 : b * (t - 1 / 2000 - z2) ≤ b * (c1 - z2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb.le
  have l3 : 0 ≤ (a + b) * (K - mg - 5 - 1 / 2000) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The arm constant exceeds the margin by at least `2100`. -/
theorem margin_add_le_armK (D : AccessDesign) (I : Run P p S) :
    (D.margin : ℝ) + 2100 ≤ armK D I := by
  have hKm : armK D I = (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21) := rfl
  have hH0 : (0 : ℝ) ≤ (I.plan.H : ℝ) := Nat.cast_nonneg _
  rw [hKm]
  linarith

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The entry term through a comparison road**: along the south-west `B`-corridor to the incoming
road, then along it to the exterior vertex. -/
theorem entry_comp_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) + 20 ≤ (100 * ((tR : ℝ) + 1)))
    (hmult : 1 ≤ D.mult) (hW5 : 5 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤) (w : Site)
    (hf : (Closure.sourceType I.plan.g o Q i).incoming.family = 0) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v π (CorridorTerm.entry w) x ≤
      ((∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellWall (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) - 4 + j + 1 / 2)) (withPhases I π x)).toReal) + (∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellComp (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4 + j + 1 / 2)) (withPhases I π x)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) (withPhases I π x)).toReal + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index) (withPhases I π x)).toReal) / I.β := by
  have hβ := I.β_pos
  have ha := aH_pos I o
  have hb := bH_pos I o
  have hW' : (5 : ℝ) ≤ (D.window : ℝ) := by exact_mod_cast hW5
  have hW2 : 2 ≤ D.window := by omega
  have hR0 : (0 : ℝ) ≤ (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ armM D I o Q := by
    unfold armM
    have := one_le_rhoH I o
    have := armK_nonneg D I
    positivity
  have hSpR : ((Sp : ℕ) : ℝ) = 2 * (100 * ((tR : ℝ) + 1)) := by rw [hSp]; push_cast; ring
  -- corridor indices
  have hzv := siteVec_sparseSite Sp v w
  have hz1 : (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) = ((v 0 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 0 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hz2 : (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) = ((v 1 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 1 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hB0 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) - (100 * ((tR : ℝ) + 1)) := by
    rw [corridor_index Sp v tR hSp 1 (siteCoord w 0), hz1]; simp
  have hA0 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) - (100 * ((tR : ℝ) + 1)) := by
    rw [corridor_index Sp v tR hSp 0 (siteCoord w 1), hz2]; simp
  -- the incoming road
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).family = 0 := hf
  obtain ⟨hlev, hUz, hKz⟩ := entry_comp_bounds D I o Q i Sp v w π x hf
  have hl : (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) = ⟨0, (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index⟩ := by rw [← hf']
  have hRL := hA (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index
  rw [← hl] at hRL
  have hposL := comparison_position I o (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) hRL
  have hstepL : ∀ q : ℤ, (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 ((q + 1 : ℤ) : ℝ) - (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 q ≤ 1 / 40 :=
    clock_step_le I o hfine (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) 0 0 (fun q => by rw [zero_add]; exact (hposL q).1)
  -- the south-west B-corridor
  have hWB := hW (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index
  rw [← PilotCorridors.road_wall_withPhases] at hWB
  have hposB := wall_position I o (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) hWB
  have hwf := abs_wallFraction_le I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index
  -- the portal
  have hm0 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW (siteCoord w 1)
    (siteCoord w 0)
  have hcB1 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) := hm0.2.2.1
  have hcB2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) + 4 := hm0.2.2.2.1
  have hP : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) = (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) := hm0.2.2.2.2.symm
  -- the meeting of the incoming road with the B-corridor
  obtain ⟨a, b, hab⟩ := road_meet I o π x hA hW (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index
  rw [← hl] at hab
  have hca1 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 a := hab.1
  have hca2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 a ≤ (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) + 4 := hab.2.1
  have hcb1 : (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.2 b := hab.2.2.1
  have hcb2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.2 b ≤ (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) + 4 := hab.2.2.2.1
  have hmeet : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.1 a = (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.1 b := hab.2.2.2.2
  -- the exterior vertex
  have hext : (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) = ⌊cutParameter (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x))⌋ := PilotCorridors.exterior_false_eq D I o _ _ _
  obtain ⟨hcl1, hcl2⟩ := floor_cut_clock (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) hstepL (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x))
  rw [← hext] at hcl1 hcl2
  rw [abs_le] at hUz hKz hwf
  -- orders
  have hMb : ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ b := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)) (by linarith)
  have hae : a ≤ (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) (by linarith)
  -- avoidance
  have hav1 : ∀ m : ℤ, ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ m → m ≤ b → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.1 m) := by
    intro m _ _
    refine avoids_col D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith) (-1) (Or.inr rfl) ?_
    have hm := (hposB m).1
    rw [abs_le] at hm ⊢
    constructor <;> linarith [hm.1, hm.2]
  have hav2 : ∀ m : ℤ, a ≤ m → m ≤ (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.1 m) := by
    intro m hm1 hm2
    have hcm1 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 a ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 m := P1.clock_monotone _ (by exact_mod_cast hm1)
    have hcm2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 m ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) := P1.clock_monotone _ (by exact_mod_cast hm2)
    obtain ⟨p0, p1⟩ := hposL m
    rw [abs_le] at p0 p1
    have l1 : aH I o * (cellCoord I o ((RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.1 m) 0 - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) ≤ aH I o * ((PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x)) + 1 / 2000 - (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    have l2 : bH I o * (cellCoord I o ((RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.1 m) 1 - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) ≤ bH I o * ((((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) + 1 / 2000 - (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    have hKm : armK D I = (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21) := rfl
    have hH0 : (0 : ℝ) ≤ (I.plan.H : ℝ) := Nat.cast_nonneg _
    refine avoids_below D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ?_
    rw [hKm] at hlev
    nlinarith
  -- the route
  obtain ⟨γ, hγ, hcost⟩ := two_piece_route D I o (Closure.sourceType I.plan.g o Q i) Sp v (RealizedAccess.environment I o (withPhases I π x))
    (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)) (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) b a (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) hMb hae hP hmeet rfl hav1 hav2
    (RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)))
    (RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) b)
    (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)))
  have hdet := detour_le_walk D I o (Closure.sourceType I.plan.g o Q i) Sp v (withPhases I π x) _ _
    (RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)))
    (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x))) γ hγ
  refine hdet.trans (div_le_div_of_nonneg_right ?_ hβ.le)
  rw [hcost]
  -- the three envelope bounds
  have c1 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) hmult hW2 (withPhases I π x)
    (cellWall (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index)) (cellWall_spec D I hdiv o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) rfl π x) hfin ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) - 4) (Sp : ℕ)
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) b ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have c2 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hmult hW2 (withPhases I π x)
    (cellComp (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w))) (cellComp_spec D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hf' π x) hfin ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4) (Sp : ℕ)
    a (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have c3 := abs_switch_le_env hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index)
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) _ (by simp only [RealizedAccess.corridorLabel]; rfl))
    (mem_nearLabels_of _ (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) _ (by simp only [hf', ↓reduceIte])) hmult (withPhases I π x) (hfin _)
    (u := b) (v := a)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) rfl
        _ π x]
      exact ⟨by simp only; linarith, by simp only; linarith⟩)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_comparison I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hf' _ π x]
      exact ⟨by simp only; linarith, by simp only; linarith⟩)
    (by rw [P1.walkPoint_int, P1.walkPoint_int]; exact congrArg toPlane hmeet.symm)
  have c4 : 0 ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index) (withPhases I π x)).toReal := ENNReal.toReal_nonneg
  have e1 : P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o (withPhases I π x)) (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) b -
      RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) b +
        RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) =
      RealizedAccess.correctedCost hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) b := rfl
  have e2 : P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o (withPhases I π x)) (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) a (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) -
      RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) +
        RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) b =
      RealizedAccess.correctedCost hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) a (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) +
        (RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) b -
          RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) a) := by
    unfold RealizedAccess.correctedCost; ring
  rw [show (Sp : ℕ) + 1 = (Sp : ℕ) + 1 from rfl] at c1 c2
  have hb1 := le_abs_self (RealizedAccess.correctedCost hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) b)
  have hb2 := le_abs_self (RealizedAccess.correctedCost hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) a (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)))
  have hb3 := le_abs_self (RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x) b -
    RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x) a)
  rw [e1, e2]
  linarith

/-- **Entry routes**: two road portions joined at a meeting, starting at the entry portal, form an
exterior walk; the detour is at most the two corrected costs and the two gauge switches. -/
theorem route_entry_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (ω : I.Ω) (ℓ₀ ℓ₁ ℓ₂ : RoadLabel) (u₀ : ℝ) {x : ℤ × ℤ}
    (i₁ j₁ i₂ j₂ : ℤ) (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (hx : (RealizedAccess.road I o ℓ₁ ω).1.1 i₁ = x)
    (hm : (RealizedAccess.road I o ℓ₂ ω).1.1 i₂ = (RealizedAccess.road I o ℓ₁ ω).1.1 j₁)
    (hav₁ : ∀ m : ℤ, i₁ ≤ m → m ≤ j₁ → Avoids D I o ty Sp v ((RealizedAccess.road I o ℓ₁ ω).1.1 m))
    (hav₂ : ∀ m : ℤ, i₂ ≤ m → m ≤ j₂ → Avoids D I o ty Sp v ((RealizedAccess.road I o ℓ₂ ω).1.1 m)) :
    RealizedAccess.detour D I o ty Sp v ω x ((RealizedAccess.road I o ℓ₂ ω).1.1 j₂)
        (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₀ ω u₀)
        (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω j₂) ≤
      (|RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ₁ ω i₁ j₁| +
          |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ₂ ω i₂ j₂| +
          |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁ -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω i₂| +
          |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₀ ω u₀ -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω i₁|) / I.β := by
  obtain ⟨γ, hγ, hcost⟩ := two_piece_route D I o ty Sp v (RealizedAccess.environment I o ω)
    (RealizedAccess.road I o ℓ₁ ω) (RealizedAccess.road I o ℓ₂ ω) i₁ j₁ i₂ j₂ h₁ h₂ hx hm rfl
    hav₁ hav₂ (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₀ ω u₀)
    (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁)
    (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω j₂)
  refine (detour_le_walk D I o ty Sp v ω _ _ _ _ γ hγ).trans
    (div_le_div_of_nonneg_right ?_ I.β_pos.le)
  rw [hcost]
  unfold RealizedAccess.correctedCost
  have h1 := le_abs_self (P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
    (RealizedAccess.road I o ℓ₁ ω) i₁ j₁ - RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁ +
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω i₁)
  have h2 := le_abs_self (P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
    (RealizedAccess.road I o ℓ₂ ω) i₂ j₂ - RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω j₂ +
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω i₂)
  have h3 := le_abs_self (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁ -
    RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω i₂)
  have h4 := le_abs_self (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₀ ω u₀ -
    RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω i₁)
  linarith

/-- **Exit routes**: two road portions joined at a meeting, starting at the exterior vertex and
ending at the exit portal. -/
theorem route_exit_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (ω : I.Ω) (ℓ₁ ℓ₂ ℓ₃ : RoadLabel) (u₃ : ℝ) {y : ℤ × ℤ}
    (i₁ j₁ i₂ j₂ : ℤ) (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (hm : (RealizedAccess.road I o ℓ₂ ω).1.1 i₂ = (RealizedAccess.road I o ℓ₁ ω).1.1 j₁)
    (hy : (RealizedAccess.road I o ℓ₂ ω).1.1 j₂ = y)
    (hav₁ : ∀ m : ℤ, i₁ ≤ m → m ≤ j₁ → Avoids D I o ty Sp v ((RealizedAccess.road I o ℓ₁ ω).1.1 m))
    (hav₂ : ∀ m : ℤ, i₂ ≤ m → m ≤ j₂ → Avoids D I o ty Sp v ((RealizedAccess.road I o ℓ₂ ω).1.1 m)) :
    RealizedAccess.detour D I o ty Sp v ω ((RealizedAccess.road I o ℓ₁ ω).1.1 i₁) y
        (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω i₁)
        (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₃ ω u₃) ≤
      (|RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ₁ ω i₁ j₁| +
          |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ₂ ω i₂ j₂| +
          |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁ -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω i₂| +
          |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω j₂ -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₃ ω u₃|) / I.β := by
  obtain ⟨γ, hγ, hcost⟩ := two_piece_route D I o ty Sp v (RealizedAccess.environment I o ω)
    (RealizedAccess.road I o ℓ₁ ω) (RealizedAccess.road I o ℓ₂ ω) i₁ j₁ i₂ j₂ h₁ h₂ rfl hm hy
    hav₁ hav₂ (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω i₁)
    (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁)
    (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₃ ω u₃)
  refine (detour_le_walk D I o ty Sp v ω _ _ _ _ γ hγ).trans
    (div_le_div_of_nonneg_right ?_ I.β_pos.le)
  rw [hcost]
  unfold RealizedAccess.correctedCost
  have h1 := le_abs_self (P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
    (RealizedAccess.road I o ℓ₁ ω) i₁ j₁ - RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁ +
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω i₁)
  have h2 := le_abs_self (P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
    (RealizedAccess.road I o ℓ₂ ω) i₂ j₂ - RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω j₂ +
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω i₂)
  have h3 := le_abs_self (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₁ ω j₁ -
    RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω i₂)
  have h4 := le_abs_self (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₂ ω j₂ -
    RealizedAccess.gauge hPF hp hMoment hμ I o ℓ₃ ω u₃)
  linarith

/-- **The entry term through a wall**: along the south-west `A`-corridor to the incoming wall,
then up the wall to the exterior vertex. -/
theorem entry_wall_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) + 20 ≤ (100 * ((tR : ℝ) + 1)))
    (hmult : 1 ≤ D.mult) (hW5 : 5 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤) (w : Site)
    (hf : (Closure.sourceType I.plan.g o Q i).incoming.family = 1) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v π (CorridorTerm.entry w) x ≤
      ((∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellComp (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4 + j + 1 / 2)) (withPhases I π x)).toReal) + (∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellWall (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) - 4 + j + 1 / 2)) (withPhases I π x)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index) (withPhases I π x)).toReal + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index) (withPhases I π x)).toReal) / I.β := by
  have hW' : (5 : ℝ) ≤ (D.window : ℝ) := by exact_mod_cast hW5
  have hW2 : 2 ≤ D.window := by omega
  have hR0 : (0 : ℝ) ≤ (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ armM D I o Q := by
    unfold armM
    have := one_le_rhoH I o
    have := armK_nonneg D I
    positivity
  have ht0 : (0 : ℝ) ≤ (tR : ℝ) := Nat.cast_nonneg _
  have hSpR : ((Sp : ℕ) : ℝ) = 2 * (100 * ((tR : ℝ) + 1)) := by rw [hSp]; push_cast; ring
  have hzv := siteVec_sparseSite Sp v w
  have hz1 : (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) = ((v 0 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 0 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hz2 : (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) = ((v 1 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 1 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hB0 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) - (100 * ((tR : ℝ) + 1)) := by
    rw [corridor_index Sp v tR hSp 1 (siteCoord w 0), hz1]; simp
  have hA0 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) - (100 * ((tR : ℝ) + 1)) := by
    rw [corridor_index Sp v tR hSp 0 (siteCoord w 1), hz2]; simp
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).family = 1 := hf
  obtain ⟨hlev, hUz, hKz⟩ := entry_wall_bounds D I hdiv o Q i Sp v w π x hf
  have hUz' := abs_le.mp hUz
  have hKz' := abs_le.mp hKz
  have hl : (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) = ⟨1, (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index⟩ := by rw [← hf']
  have hWL := hW (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index
  rw [← PilotCorridors.road_wall_withPhases, ← hl] at hWL
  have hposL := wall_position I o (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) hWL
  have hstepL : ∀ q : ℤ, (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 ((q + 1 : ℤ) : ℝ) - (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 q ≤ 1 / 40 :=
    clock_step_le I o hfine (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) 1 (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) (fun q => (hposL q).2)
  have hposA := comparison_position I o (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)) (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) (hA (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index)
  have hm0 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW (siteCoord w 1)
    (siteCoord w 0)
  have hcA1 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) := hm0.1
  have hcA2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) + 4 := hm0.2.1
  have hcB1 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) := hm0.2.2.1
  have hcB2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) + 4 := hm0.2.2.2.1
  have hP : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) = (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) := hm0.2.2.2.2
  obtain ⟨a, b, hab⟩ := road_meet I o π x hA hW (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index
  rw [← hl] at hab
  have hca1 : (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.2 a := hab.1
  have hca2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.2 a ≤ (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index : ℤ) : ℝ) + 4 := hab.2.1
  have hcb1 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) - 4 ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 b := hab.2.2.1
  have hcb2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 b ≤ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) + 4 := hab.2.2.2.1
  have hmeet : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.1 a = (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.1 b := hab.2.2.2.2
  have hext : (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) = ⌊cutParameter (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x))⌋ := PilotCorridors.exterior_false_eq D I o _ _ _
  obtain ⟨hcl1, hcl2⟩ := floor_cut_clock (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)) hstepL (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) (sparseSite Sp v w) (withPhases I π x))
  rw [← hext] at hcl1 hcl2
  have hMa : ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ a := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x))
    (by linarith only [hcA2, hca1, hKz'.1, hB0, hsp, hR0])
  have hbe : b ≤ (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x))
    (by linarith only [hcb2, hcl1, hUz'.1, hA0, hsp, hR0])
  have hav1 : ∀ m : ℤ, ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ≤ m → m ≤ a → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (withPhases I π x)).1.1 m) := fun m _ _ =>
    avoids_row D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith only [hsp, hM0]) (-1) (Or.inr rfl)
      (abs_shift_le (hposA m).2 (by rw [hA0]; ring))
  have hK := margin_add_le_armK D I
  have hav2 : ∀ m : ℤ, b ≤ m → m ≤ (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.1 m) := by
    intro m hm1 hm2
    have hcm1 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 b ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 m := P1.clock_monotone _ (by exact_mod_cast hm1)
    have hcm2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 m ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (withPhases I π x)).1.2 (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) := P1.clock_monotone _ (by exact_mod_cast hm2)
    obtain ⟨h0, h1, hlv⟩ := below_conds (aH_pos I o) (bH_pos I o) hsp hR0 hK (hposL m).1
      (hposL m).2 (by linarith only [hcb1, hcm1, hA0]) (by linarith only [hcm2, hcl2]) hKz hUz hlev
    exact avoids_below D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith only [hsp, hM0]) h0 h1 hlv
  have c1 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) hmult hW2 (withPhases I π x)
    (cellComp (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1))) (cellComp_spec D I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) rfl π x) hfin ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4) (Sp : ℕ)
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) a ⟨hcA1, by linarith only [hcA2, hSpR, ht0]⟩
    ⟨by linarith only [hca1, hKz'.1, hB0, hsp, hR0],
      by linarith only [hca2, hKz'.2, hB0, hSpR, hsp, hR0]⟩
  have c2 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hmult hW2 (withPhases I π x)
    (cellWall (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index)) (cellWall_spec D I hdiv o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hf' π x) hfin ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) - 4) (Sp : ℕ)
    b (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x)) ⟨hcb1, by linarith only [hcb2, hSpR, ht0]⟩
    ⟨by linarith only [hcl1, hUz'.1, hA0, hsp, hR0],
      by linarith only [hcl2, hUz'.2, hA0, hSpR, hsp, hR0]⟩
  have c3 := abs_switch_le_env hPF hp hMoment hμ D I o ((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index)
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) _ (by simp only [RealizedAccess.corridorLabel, ↓reduceIte]))
    (mem_nearLabels_of _ (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) _ (by simp only [hf', one_ne_zero, ↓reduceIte])) hmult (withPhases I π x) (hfin _)
    (u := a) (v := b)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_comparison I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) rfl _ π x]
      simp only
      exact ⟨by linarith only [hca1, hW'], by linarith only [hca2, hW']⟩)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) hf'
        _ π x]
      simp only
      exact ⟨by linarith only [hcb1, hW'], by linarith only [hcb2, hW']⟩)
    (by rw [P1.walkPoint_int, P1.walkPoint_int]; exact congrArg toPlane hmeet)
  have c4 := abs_switch_le_env hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index)
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) _ (by simp only [RealizedAccess.corridorLabel]; rfl))
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) _ (by simp only [RealizedAccess.corridorLabel, ↓reduceIte]))
    hmult (withPhases I π x) (hfin _) (u := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x))) (v := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)))
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) rfl
        _ π x]
      simp only
      exact ⟨by linarith only [hcB1, hW'], by linarith only [hcB2, hW']⟩)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_comparison I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) rfl _ π x]
      simp only
      exact ⟨by linarith only [hcA1, hW'], by linarith only [hcA2, hW']⟩)
    (by rw [P1.walkPoint_int, P1.walkPoint_int]; exact congrArg toPlane hP.symm)
  exact (route_entry_le hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v (withPhases I π x) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1) (siteCoord w 0) (withPhases I π x)) a b (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) false (withPhases I π x))
    hMa hbe rfl hmeet.symm hav1 hav2).trans
    (div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add c1 c2) c3) c4) I.β_pos.le)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
