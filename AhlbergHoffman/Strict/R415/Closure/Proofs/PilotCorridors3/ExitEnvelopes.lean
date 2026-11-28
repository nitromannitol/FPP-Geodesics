/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.DetourEnvelopes
import Mathlib.Tactic

/-! # Envelope bounds of the exit terms

On the tracking event, each exit term is at most the normalized corrected cost of an exterior walk
from the exterior vertex along the outgoing road to the north-east corridor it meets, then along
that corridor to the north-east portal (`route_exit_le`). The outgoing-road portion lies in the
corridor cell above the site's halo band (`avoids_above`, via `above_conds_comp` and
`above_conds_wall`), and the corridor portion near the north-east corridor column or row.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The corridor indices around a sparse site: the south-west corridors lie half a spacing below
the site's coordinates and the north-east corridors half a spacing above. -/
theorem corridor_indices (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1)) (w : Site) :
    (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) - (100 * ((tR : ℝ) + 1)) ∧ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) - (100 * ((tR : ℝ) + 1)) ∧ (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) + (100 * ((tR : ℝ) + 1)) ∧ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index : ℤ) : ℝ) = (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) + (100 * ((tR : ℝ) + 1)) := by
  have hSpR : ((Sp : ℕ) : ℝ) = 2 * (100 * ((tR : ℝ) + 1)) := by rw [hSp]; push_cast; ring
  have hzv := siteVec_sparseSite Sp v w
  have hz1 : (((siteVec (sparseSite Sp v w)).1 : ℤ) : ℝ) = ((v 0 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 0 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hz2 : (((siteVec (sparseSite Sp v w)).2 : ℤ) : ℝ) = ((v 1 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 1 : ℝ) := by
    rw [hzv]; push_cast; ring
  have e1 := corridor_index Sp v tR hSp 1 (siteCoord w 0 + 1)
  have e0 := corridor_index Sp v tR hSp 0 (siteCoord w 1 + 1)
  have f1 := corridor_index Sp v tR hSp 1 (siteCoord w 0)
  have f0 := corridor_index Sp v tR hSp 0 (siteCoord w 1)
  simp only [one_ne_zero, ↓reduceIte, Int.cast_add, Int.cast_one] at e1 e0 f1 f0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f1, hz1]
  · rw [f0, hz2]
  · rw [e1, hz1, hSpR]; ring
  · rw [e0, hz2, hSpR]; ring

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The exit term through a comparison road**: along the outgoing road to the north-east
`B`-corridor, then along it to the north-east portal. -/
theorem exit_comp_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) + 20 ≤ (100 * ((tR : ℝ) + 1)))
    (hmult : 1 ≤ D.mult) (hW5 : 5 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤) (w : Site)
    (hf : (Closure.sourceType I.plan.g o Q i).outgoing.family = 0) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v π (CorridorTerm.exit w) x ≤
      ((∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellComp (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) + 3 + j + 1 / 2)) (withPhases I π x)).toReal) + (∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellWall (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) - 4 + j + 1 / 2)) (withPhases I π x)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) (withPhases I π x)).toReal + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index) (withPhases I π x)).toReal) / I.β := by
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
  obtain ⟨hB0, hA0, hB1, hA1⟩ := corridor_indices Sp v tR hSp w
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).family = 0 := hf
  obtain ⟨hlev, hUz, hKz⟩ := exit_comp_bounds D I o Q i Sp v w π x hf
  have hUz' := abs_le.mp hUz
  have hKz' := abs_le.mp hKz
  have hl : (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) = ⟨0, (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index⟩ := by rw [← hf']
  have hRO := hA (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index
  rw [← hl] at hRO
  have hposO := comparison_position I o (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) hRO
  have hstepO : ∀ q : ℤ, (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 ((q + 1 : ℤ) : ℝ) - (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 q ≤ 1 / 40 :=
    clock_step_le I o hfine (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) 0 0 (fun q => by rw [zero_add]; exact (hposO q).1)
  have hWB := hW (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index
  rw [← PilotCorridors.road_wall_withPhases] at hWB
  have hposB := wall_position I o (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) hWB
  have hm1 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW (siteCoord w 1 + 1)
    (siteCoord w 0 + 1)
  have hcA1 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) := hm1.1
  have hcA2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) ≤ (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) + 4 := hm1.2.1
  have hcB1 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) := hm1.2.2.1
  have hcB2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) ≤ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) + 4 := hm1.2.2.2.1
  have hP : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) = (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) := hm1.2.2.2.2
  obtain ⟨a, b, hab⟩ := road_meet I o π x hA hW (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index
  rw [← hl] at hab
  have hca1 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 a := hab.1
  have hca2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 a ≤ (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) + 4 := hab.2.1
  have hcb1 : (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.2 b := hab.2.2.1
  have hcb2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.2 b ≤ (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) + 4 := hab.2.2.2.1
  have hmeet : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.1 a = (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.1 b := hab.2.2.2.2
  have hext : (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) = ⌈cutParameter (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x))⌉ := PilotCorridors.exterior_true_eq D I o _ _ _
  obtain ⟨hcl1, hcl2⟩ := ceil_cut_clock (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) hstepO (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x))
  rw [← hext] at hcl1 hcl2
  have hea : (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) ≤ a := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x))
    (by linarith only [hcl2, hca1, hUz'.2, hB1, hsp, hR0])
  have hbM : b ≤ ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x))
    (by linarith only [hcb2, hcB1, hKz'.2, hA1, hsp, hR0])
  have hK := margin_add_le_armK D I
  have hav1 : ∀ m : ℤ, (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) ≤ m → m ≤ a → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.1 m) := by
    intro m hm1 hm2
    have hcm1 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 m := P1.clock_monotone _ (by exact_mod_cast hm1)
    have hcm2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 m ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 a := P1.clock_monotone _ (by exact_mod_cast hm2)
    obtain ⟨h0, h1, hlv⟩ := above_conds_comp (aH_pos I o) (bH_pos I o) hsp hR0 hK (hposO m).1
      (hposO m).2 (by linarith only [hcl1, hcm1]) (by linarith only [hcm2, hca2, hB1]) hKz hUz hlev
    exact avoids_above D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith only [hsp, hM0]) h0 h1 hlv
  have hav2 : ∀ m : ℤ, b ≤ m → m ≤ ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (withPhases I π x)).1.1 m) := fun m _ _ =>
    avoids_col D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith only [hsp, hM0]) 1 (Or.inl rfl)
      (abs_shift_le (hposB m).1 (by rw [hB1]; ring))
  have c1 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hmult hW2 (withPhases I π x)
    (cellComp (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w))) (cellComp_spec D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hf' π x) hfin ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) + 3) (Sp : ℕ)
    (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) a ⟨by linarith only [hcl1, hUz'.1, hB0, hsp, hR0],
      by linarith only [hcl2, hUz'.2, hB0, hSpR, hsp, hR0]⟩
    ⟨by linarith only [hca1, hB0, hB1, hsp, hR0, hM0], by linarith only [hca2, hB0, hB1, hSpR]⟩
  have c2 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) hmult hW2 (withPhases I π x)
    (cellWall (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index)) (cellWall_spec D I hdiv o (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) rfl π x) hfin ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) - 4)
    (Sp : ℕ) b ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) ⟨hcb1, by linarith only [hcb2, hSpR, ht0]⟩
    ⟨by linarith only [hcB1, hKz'.2, hA1, hsp, hR0],
      by linarith only [hcB2, hKz'.1, hA1, hSpR, hsp, hR0]⟩
  have c3 := abs_switch_le_env hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index)
    (mem_nearLabels_of _ (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) _ (by simp only [hf', ↓reduceIte]))
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) _ (by simp only [RealizedAccess.corridorLabel]; rfl)) hmult (withPhases I π x)
    (hfin _) (u := a) (v := b)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_comparison I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hf' _ π x]
      simp only
      exact ⟨by linarith only [hca1, hW'], by linarith only [hca2, hW']⟩)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) rfl
        _ π x]
      simp only
      exact ⟨by linarith only [hcb1, hW'], by linarith only [hcb2, hW']⟩)
    (by rw [P1.walkPoint_int, P1.walkPoint_int]; exact congrArg toPlane hmeet)
  have c4 := abs_switch_le_env hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index)
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) _ (by simp only [RealizedAccess.corridorLabel]; rfl))
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) _ (by simp only [RealizedAccess.corridorLabel, ↓reduceIte]))
    hmult (withPhases I π x) (hfin _) (u := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x))) (v := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)))
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) rfl
        _ π x]
      simp only
      exact ⟨by linarith only [hcB1, hW'], by linarith only [hcB2, hW']⟩)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_comparison I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) rfl _ π x]
      simp only
      exact ⟨by linarith only [hcA1, hW'], by linarith only [hcA2, hW']⟩)
    (by rw [P1.walkPoint_int, P1.walkPoint_int]; exact congrArg toPlane hP.symm)
  exact (route_exit_le hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v (withPhases I π x) (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) a b
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) hea hbM hmeet.symm hP.symm hav1 hav2).trans
    (div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add c1 c2) c3) c4) I.β_pos.le)

/-- **The exit term through a wall**: up the outgoing wall to the north-east `A`-corridor, then
along it to the north-east portal. -/
theorem exit_wall_le (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) + 20 ≤ (100 * ((tR : ℝ) + 1)))
    (hmult : 1 ≤ D.mult) (hW5 : 5 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤) (w : Site)
    (hf : (Closure.sourceType I.plan.g o Q i).outgoing.family = 1) :
    RealizedAccess.rawTerm hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v π (CorridorTerm.exit w) x ≤
      ((∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellWall (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + 3 + j + 1 / 2)) (withPhases I π x)).toReal) + (∑ j ∈ Finset.range ((Sp : ℕ) + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellComp (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - 4 + j + 1 / 2)) (withPhases I π x)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index) (withPhases I π x)).toReal + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index) (withPhases I π x)).toReal) / I.β := by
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
  obtain ⟨hB0, hA0, hB1, hA1⟩ := corridor_indices Sp v tR hSp w
  have hf' : (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).family = 1 := hf
  obtain ⟨hlev, hUz, hKz⟩ := exit_wall_bounds D I hdiv o Q i Sp v w π x hf
  have hUz' := abs_le.mp hUz
  have hKz' := abs_le.mp hKz
  have hl : (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) = ⟨1, (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index⟩ := by rw [← hf']
  have hWO := hW (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index
  rw [← PilotCorridors.road_wall_withPhases, ← hl] at hWO
  have hposO := wall_position I o (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) hWO
  have hstepO : ∀ q : ℤ, (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 ((q + 1 : ℤ) : ℝ) - (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 q ≤ 1 / 40 :=
    clock_step_le I o hfine (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) 1 (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) (fun q => (hposO q).2)
  have hposA := comparison_position I o (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)) (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index : ℤ) : ℝ) (hA (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index)
  have hm1 := corridor_meet_window hPF hp hMoment hμ I hdiv o Sp v π x hA hW (siteCoord w 1 + 1)
    (siteCoord w 0 + 1)
  have hcA1 : (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) := hm1.1
  have hcA2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.2 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) ≤ (((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index : ℤ) : ℝ) + 4 := hm1.2.1
  obtain ⟨a, b, hab⟩ := road_meet I o π x hA hW (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index
  rw [← hl] at hab
  have hca1 : (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - 4 ≤ (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.2 a := hab.1
  have hca2 : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.2 a ≤ (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) + 4 := hab.2.1
  have hcb1 : (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) - 4 ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 b := hab.2.2.1
  have hcb2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 b ≤ (((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + 4 := hab.2.2.2.1
  have hmeet : (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.1 a = (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.1 b := hab.2.2.2.2
  have hext : (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) = ⌈cutParameter (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x))⌉ := PilotCorridors.exterior_true_eq D I o _ _ _
  obtain ⟨hcl1, hcl2⟩ := ceil_cut_clock (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)) hstepO (PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 (sparseSite Sp v w) (withPhases I π x))
  rw [← hext] at hcl1 hcl2
  have hEb : (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) ≤ b := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x))
    (by linarith only [hcl2, hcb1, hUz'.2, hA1, hsp, hR0])
  have haM : a ≤ ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) := Deterministic.Replacement.occurrence_le_of_clock_lt (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x))
    (by linarith only [hca2, hcA1, hKz'.2, hB1, hsp, hR0])
  have hK := margin_add_le_armK D I
  have hav1 : ∀ m : ℤ, (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) ≤ m → m ≤ b → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.1 m) := by
    intro m hm1 hm2
    have hcm1 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 m := P1.clock_monotone _ (by exact_mod_cast hm1)
    have hcm2 : (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 m ≤ (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (withPhases I π x)).1.2 b := P1.clock_monotone _ (by exact_mod_cast hm2)
    obtain ⟨h0, h1, hlv⟩ := above_conds_wall (aH_pos I o) (bH_pos I o) hsp hR0 hK (hposO m).1
      (hposO m).2 (by linarith only [hcl1, hcm1]) (by linarith only [hcm2, hcb2, hA1]) hKz hUz hlev
    exact avoids_above D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith only [hsp, hM0]) h0 h1 hlv
  have hav2 : ∀ m : ℤ, a ≤ m → m ≤ ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) → Avoids D I o (Closure.sourceType I.plan.g o Q i) Sp v ((RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x)).1.1 m) := fun m _ _ =>
    avoids_row D I o (Closure.sourceType I.plan.g o Q i) Sp v w (100 * ((tR : ℝ) + 1)) hSpR (by linarith only [hsp, hM0]) 1 (Or.inl rfl)
      (abs_shift_le (hposA m).2 (by rw [hA1]; ring))
  have c1 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hmult hW2 (withPhases I π x)
    (cellWall (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index)) (cellWall_spec D I hdiv o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hf' π x) hfin ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + 3)
    (Sp : ℕ) (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) b ⟨by linarith only [hcl1, hUz'.1, hA0, hsp, hR0],
      by linarith only [hcl2, hUz'.2, hA0, hSpR, hsp, hR0]⟩
    ⟨by linarith only [hcb1, hA0, hA1, hsp, hR0, hM0], by linarith only [hcb2, hA0, hA1, hSpR]⟩
  have c2 := abs_correctedCost_chain_le hPF hp hMoment hμ D I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) hmult hW2 (withPhases I π x)
    (cellComp (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1))) (cellComp_spec D I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) rfl π x) hfin ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - 4) (Sp : ℕ)
    a ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) ⟨hca1, by linarith only [hca2, hSpR, ht0]⟩
    ⟨by linarith only [hcA1, hKz'.2, hB1, hsp, hR0],
      by linarith only [hcA2, hKz'.1, hB1, hSpR, hsp, hR0]⟩
  have c3 := abs_switch_le_env hPF hp hMoment hμ D I o ((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index)
    (mem_nearLabels_of _ (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) _ (by simp only [hf', one_ne_zero, ↓reduceIte]))
    (mem_nearLabels_of _ (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) _ (by simp only [RealizedAccess.corridorLabel, ↓reduceIte]))
    hmult (withPhases I π x) (hfin _) (u := b) (v := a)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) hf'
        _ π x]
      simp only
      exact ⟨by linarith only [hcb1, hW'], by linarith only [hcb2, hW']⟩)
    (by
      show _ ∈ Icc _ _
      rw [PilotCorridors.centerLevel_comparison I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) rfl _ π x]
      simp only
      exact ⟨by linarith only [hca1, hW'], by linarith only [hca2, hW']⟩)
    (by rw [P1.walkPoint_int, P1.walkPoint_int]; exact congrArg toPlane hmeet.symm)
  have c4 : |RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) -
      RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (withPhases I π x) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x))| ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index) (withPhases I π x)).toReal := by
    rw [sub_self, abs_zero]
    exact ENNReal.toReal_nonneg
  exact (route_exit_le hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v (withPhases I π x) (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) true (withPhases I π x)) b a
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (siteCoord w 1 + 1) (siteCoord w 0 + 1) (withPhases I π x)) hEb haM hmeet rfl hav1 hav2).trans
    (div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add c1 c2) c3) c4) I.β_pos.le)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

