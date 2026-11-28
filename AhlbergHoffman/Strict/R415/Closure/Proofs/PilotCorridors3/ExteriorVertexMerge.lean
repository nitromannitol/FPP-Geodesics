/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.CorridorMerge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CorridorEndpoint
import Mathlib.Tactic

/-! # The exterior vertex and its gauge on merged samples

The ideal exterior point of a test road is the point of its nominal line at h-level
`slab ∓ K(a+b)` relative to its site. A cell `cc` within `1` of it (`entry_center`, `exit_center`)
has h-level within `2(a+b)` of that, and lies within `armM + 1` of the site. Every cell within
`Rb = 4 phasedRadius + 30` of `cc` is then unobserved (`box_not_observed_*`): for the own site its
level misses the halo's band by `(100(8H+21) − Rb − 4)(a+b)`, and every other site is `Sp` away.
So a merged sample and its first sample agree on the neighbourhood `neighborhood I o Rb cc`, and the
transport lemmas for near labels apply on the window `[u* − 3, u* + 3]` around the exterior clock `u*`: a window
shift of the test road (`windowShift_near`), the weights on its edges there under tracking
(`env_agree_near`) and the marked gauges of the periods there (`phasedGauge_label_agree`). The
exterior parameters then differ by the shift, so the vertices agree and so do the interpolated
gauges (`interpolatedGauge_shift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The exterior clock -/

theorem exteriorClock_comparison (D : AccessDesign) (I : Run P p S) (o : Fin 2) (l : RoadLabel)
    (hf : l.family = 0) (base sign : ℝ) (z : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω) :
    aH I o * PilotCorridors.exteriorClock D I o l base sign z (withPhases I π x) =
      base + (siteVec z).1 * aH I o + (siteVec z).2 * bH I o + sign * armK D I * (aH I o + bH I o) -
        (l.index : ℝ) * bH I o := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  have hx1 := meshPoint_comparison_fst I o l hf π x
  have hx2 := PilotCorridors.meshPoint_comparison I o l hf (withPhases I π x)
  unfold PilotCorridors.exteriorClock
  simp only [hf, ↓reduceIte, hx1, hx2, sub_zero]
  rw [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
    show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
    abs_of_pos ha, abs_of_pos hb]
  unfold armK
  field_simp
  try ring

theorem exteriorClock_wall (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (l : RoadLabel)
    (hf : l.family = 1) (base sign : ℝ) (z : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω) :
    bH I o * (PilotCorridors.wallFraction I o π l.index +
        PilotCorridors.exteriorClock D I o l base sign z (withPhases I π x)) =
      base + (siteVec z).1 * aH I o + (siteVec z).2 * bH I o + sign * armK D I * (aH I o + bH I o) -
        (l.index : ℝ) * aH I o := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  have hf0 : l.family ≠ 0 := by rw [hf]; decide
  have hx1 := PilotCorridors.meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o) l hf
    (withPhases I π x)
  have hx2 := meshPoint_wall_snd I o hdiv l hf π x
  unfold PilotCorridors.exteriorClock
  simp only [hf0, ↓reduceIte, hx1, hx2]
  rw [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
    show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
    abs_of_pos ha, abs_of_pos hb]
  unfold armK
  field_simp
  try ring

theorem centerLevel_comparison' (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hf : l.family = 0)
    (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω) :
    RealizedAccess.centerLevel I o l c (withPhases I π x) = (c.1 : ℝ) + 1 / 2 := by
  have hx1 := meshPoint_comparison_fst I o l hf π x
  unfold RealizedAccess.centerLevel
  simp only [hf, ↓reduceIte, hx1, sub_zero]

theorem centerLevel_wall' (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (l : RoadLabel) (hf : l.family = 1) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x : I.Ω) :
    RealizedAccess.centerLevel I o l c (withPhases I π x) =
      (c.2 : ℝ) + 1 / 2 - PilotCorridors.wallFraction I o π l.index := by
  have hf0 : l.family ≠ 0 := by rw [hf]; decide
  have hx2 := meshPoint_wall_snd I o hdiv l hf π x
  unfold RealizedAccess.centerLevel
  simp only [hf0, ↓reduceIte, hx2]

theorem mem_nearLabels_self (l : RoadLabel) (c : ℤ × ℤ)
    (h : (if l.family = 0 then c.2 else c.1) = l.index) : l ∈ nearLabels 0 c := by
  refine Finset.mem_image.2 ⟨(l.family, 0), ?_, ?_⟩
  · simp
  · simp only [add_zero, h]

/-! ### A cell at the ideal exterior point -/

/-- **A cell at the ideal entry exterior point** of a source type: the incoming road is a near label
of it, the exterior clock is within `1` of its center level, its h-level is at most the exterior
level, and it lies within `armM + 1` of the site. -/
theorem entry_center (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (z : Site) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (x : I.Ω) :
    ∃ cc : ℤ × ℤ, shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z ∈ nearLabels 0 cc ∧
      |PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z)
          ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) (-1) z (withPhases I π x) -
        RealizedAccess.centerLevel I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z) cc
          (withPhases I π x)| ≤ 1 ∧
      aH I o * ((cc.1 : ℝ) - (siteVec z).1) + bH I o * ((cc.2 : ℝ) - (siteVec z).2) ≤
        ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) - armK D I * (aH I o + bH I o) ∧
      |(cc.1 : ℝ) - (siteVec z).1| ≤ armM D I o Q + 1 ∧
      |(cc.2 : ℝ) - (siteVec z).2| ≤ armM D I o Q + 1 := by
  set ty := Closure.sourceType I.plan.g o Q i with hty
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabLow I o Q i
  have hc0 := abs_testInt_le Q (i.1 0)
  have hc1 := abs_testInt_le Q (i.1 1)
  have hδ0 : (0 : ℝ) ≤ ((i.2 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 2)
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hM : (Q : ℝ) + 2 ≤ armM D I o Q := by
    unfold armM
    have : (0 : ℝ) ≤ (armK D I + 12) * (1 + rhoH I o) := by
      have := one_le_rhoH I o
      positivity
    linarith
  rcases PilotCorridors.fin_two_cases (i.2 0) with hf | hf
  · have hf' : (shiftLabel ty.incoming z).family = 0 := hf
    have hidx : (((shiftLabel ty.incoming z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).2 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, ↓reduceIte, Int.cast_add, Int.cast_natCast]
    set u := PilotCorridors.exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z
      (withPhases I π x) with hu_def
    have hu := exteriorClock_comparison D I o (shiftLabel ty.incoming z) hf' (ty.slabLow : ℝ) (-1)
      z π x
    rw [← hu_def, hidx] at hu
    obtain ⟨-, r2, -⟩ := entry_real (p := aH I o) (q := bH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 0)) (cτ := Closure.testInt Q (i.1 1))
      (δ := ((i.2 2 : ℕ) : ℝ)) (s := u - (siteVec z).1) (slab := (ty.slabLow : ℝ))
      (α := u - (siteVec z).1) (τ := (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ))
      ha hb hρa hba hK hc0 hc1 hδ0 hδ1 hs1 hs2 (by linear_combination hu) (by simp) (by linarith)
      (by linarith)
    have fl1 := Int.floor_le u
    have fl2 := Int.lt_floor_add_one u
    refine ⟨(⌊u⌋, (shiftLabel ty.incoming z).index),
      mem_nearLabels_self _ _ (by simp only [hf', ↓reduceIte]), ?_, ?_, ?_, ?_⟩
    · rw [centerLevel_comparison' I o _ hf' _ π x]
      rw [abs_le]
      constructor <;> linarith
    · have e : aH I o * ((⌊u⌋ : ℝ) - (siteVec z).1) ≤ aH I o * (u - (siteVec z).1) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      simp only
      rw [hidx]
      nlinarith
    · simp only
      have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
      rw [abs_le] at r2 ⊢
      constructor <;> linarith [r2.1, r2.2]
    · simp only
      rw [hidx, abs_le]
      rw [abs_le] at hc1
      constructor <;> linarith [hc1.1, hc1.2]
  · have hf' : (shiftLabel ty.incoming z).family = 1 := hf
    have hf0 : (shiftLabel ty.incoming z).family ≠ 0 := by rw [hf']; decide
    have hidx : (((shiftLabel ty.incoming z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).1 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, one_ne_zero, ↓reduceIte, Int.cast_add,
        Int.cast_natCast]
    set u := PilotCorridors.exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z
      (withPhases I π x) with hu_def
    set wf := PilotCorridors.wallFraction I o π (shiftLabel ty.incoming z).index with hwf
    have hu := exteriorClock_wall D I hdiv o (shiftLabel ty.incoming z) hf' (ty.slabLow : ℝ) (-1)
      z π x
    rw [← hu_def, ← hwf, hidx] at hu
    obtain ⟨-, r2, -⟩ := entry_real (p := bH I o) (q := aH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 1)) (cτ := Closure.testInt Q (i.1 0))
      (δ := ((i.2 2 : ℕ) : ℝ)) (s := wf + u - (siteVec z).2) (slab := (ty.slabLow : ℝ))
      (α := wf + u - (siteVec z).2) (τ := (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ))
      hb ha hρb hab hK hc1 hc0 hδ0 hδ1 (by linarith) (by linarith) (by linear_combination hu)
      (by simp) (by linarith) (by linarith)
    have fl1 := Int.floor_le (wf + u)
    have fl2 := Int.lt_floor_add_one (wf + u)
    refine ⟨((shiftLabel ty.incoming z).index, ⌊wf + u⌋),
      mem_nearLabels_self _ _ (by simp only [hf0, ↓reduceIte]), ?_, ?_, ?_, ?_⟩
    · rw [centerLevel_wall' I hdiv o _ hf' _ π x, ← hwf]
      rw [abs_le]
      constructor <;> linarith
    · have e : bH I o * ((⌊wf + u⌋ : ℝ) - (siteVec z).2) ≤ bH I o * (wf + u - (siteVec z).2) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.le
      simp only
      rw [hidx]
      nlinarith
    · simp only
      rw [hidx, abs_le]
      rw [abs_le] at hc0
      constructor <;> linarith [hc0.1, hc0.2]
    · simp only
      have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
      rw [abs_le] at r2 ⊢
      constructor <;> linarith [r2.1, r2.2]

/-- **A cell at the ideal exit exterior point** of a source type: the incoming road is a near label
of it, the exterior clock is within `1` of its center level, its h-level is at least the exterior
level minus `a + b`, and it lies within `armM + 1` of the site. -/
theorem exit_center (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (z : Site) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (x : I.Ω) :
    ∃ cc : ℤ × ℤ, shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z ∈ nearLabels 0 cc ∧
      |PilotCorridors.exteriorClock D I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z)
          ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) 1 z (withPhases I π x) -
        RealizedAccess.centerLevel I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z) cc
          (withPhases I π x)| ≤ 1 ∧
      ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) + armK D I * (aH I o + bH I o) -
          (aH I o + bH I o) ≤
        aH I o * ((cc.1 : ℝ) - (siteVec z).1) + bH I o * ((cc.2 : ℝ) - (siteVec z).2) ∧
      |(cc.1 : ℝ) - (siteVec z).1| ≤ armM D I o Q + 1 ∧
      |(cc.2 : ℝ) - (siteVec z).2| ≤ armM D I o Q + 1 := by
  set ty := Closure.sourceType I.plan.g o Q i with hty
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabHigh I o Q i
  have hc0 := abs_testInt_le Q (i.1 2)
  have hc1 := abs_testInt_le Q (i.1 3)
  have hδ0 : (0 : ℝ) ≤ ((i.2 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 3)
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hM : (Q : ℝ) + 2 ≤ armM D I o Q := by
    unfold armM
    have : (0 : ℝ) ≤ (armK D I + 12) * (1 + rhoH I o) := by
      have := one_le_rhoH I o
      positivity
    linarith
  rcases PilotCorridors.fin_two_cases (i.2 1) with hf | hf
  · have hf' : (shiftLabel ty.outgoing z).family = 0 := hf
    have hidx : (((shiftLabel ty.outgoing z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).2 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, ↓reduceIte, Int.cast_add, Int.cast_natCast]
    set u := PilotCorridors.exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z
      (withPhases I π x) with hu_def
    have hu := exteriorClock_comparison D I o (shiftLabel ty.outgoing z) hf' (ty.slabHigh : ℝ) 1
      z π x
    rw [← hu_def, hidx] at hu
    obtain ⟨-, r2, -⟩ := exit_real (p := aH I o) (q := bH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 2)) (cτ := Closure.testInt Q (i.1 3))
      (δ := ((i.2 3 : ℕ) : ℝ)) (s := u - (siteVec z).1) (slab := (ty.slabHigh : ℝ))
      (α := u - (siteVec z).1) (τ := (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ))
      ha hb hρa hba hK hc0 hc1 hδ0 hδ1 hs1 hs2 (by linear_combination hu) (by simp) (by linarith)
      (by linarith)
    have fl1 := Int.floor_le u
    have fl2 := Int.lt_floor_add_one u
    refine ⟨(⌊u⌋, (shiftLabel ty.outgoing z).index),
      mem_nearLabels_self _ _ (by simp only [hf', ↓reduceIte]), ?_, ?_, ?_, ?_⟩
    · rw [centerLevel_comparison' I o _ hf' _ π x]
      rw [abs_le]
      constructor <;> linarith
    · have e : aH I o * (u - 1 - (siteVec z).1) ≤ aH I o * ((⌊u⌋ : ℝ) - (siteVec z).1) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      simp only
      rw [hidx]
      nlinarith
    · simp only
      have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
      rw [abs_le] at r2 ⊢
      constructor <;> linarith [r2.1, r2.2]
    · simp only
      rw [hidx, abs_le]
      rw [abs_le] at hc1
      constructor <;> linarith [hc1.1, hc1.2]
  · have hf' : (shiftLabel ty.outgoing z).family = 1 := hf
    have hf0 : (shiftLabel ty.outgoing z).family ≠ 0 := by rw [hf']; decide
    have hidx : (((shiftLabel ty.outgoing z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).1 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, one_ne_zero, ↓reduceIte, Int.cast_add,
        Int.cast_natCast]
    set u := PilotCorridors.exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z
      (withPhases I π x) with hu_def
    set wf := PilotCorridors.wallFraction I o π (shiftLabel ty.outgoing z).index with hwf
    have hu := exteriorClock_wall D I hdiv o (shiftLabel ty.outgoing z) hf' (ty.slabHigh : ℝ) 1
      z π x
    rw [← hu_def, ← hwf, hidx] at hu
    obtain ⟨-, r2, -⟩ := exit_real (p := bH I o) (q := aH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 3)) (cτ := Closure.testInt Q (i.1 2))
      (δ := ((i.2 3 : ℕ) : ℝ)) (s := wf + u - (siteVec z).2) (slab := (ty.slabHigh : ℝ))
      (α := wf + u - (siteVec z).2) (τ := (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ))
      hb ha hρb hab hK hc1 hc0 hδ0 hδ1 (by linarith) (by linarith) (by linear_combination hu)
      (by simp) (by linarith) (by linarith)
    have fl1 := Int.floor_le (wf + u)
    have fl2 := Int.lt_floor_add_one (wf + u)
    refine ⟨((shiftLabel ty.outgoing z).index, ⌊wf + u⌋),
      mem_nearLabels_self _ _ (by simp only [hf0, ↓reduceIte]), ?_, ?_, ?_, ?_⟩
    · rw [centerLevel_wall' I hdiv o _ hf' _ π x, ← hwf]
      rw [abs_le]
      constructor <;> linarith
    · have e : bH I o * (wf + u - 1 - (siteVec z).2) ≤ bH I o * ((⌊wf + u⌋ : ℝ) - (siteVec z).2) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.le
      simp only
      rw [hidx]
      nlinarith
    · simp only
      rw [hidx, abs_le]
      rw [abs_le] at hc0
      constructor <;> linarith [hc0.1, hc0.2]
    · simp only
      have hMd : armM D I o Q = (Q : ℝ) + (armK D I + 12) * (1 + rhoH I o) + 2 := rfl
      rw [abs_le] at r2 ⊢
      constructor <;> linarith [r2.1, r2.2]

/-! ### The unobserved box around the exterior point -/

/-- **Cells near a cell close to a site, other than the site's own halo, are unobserved.** -/
theorem box_not_observed (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ) (hSp : (Sp : ℕ) = 200 * (tR + 1)) (w : Site)
    {cc : ℤ × ℤ} {Rb : ℕ} {M : ℝ}
    (h1 : |(cc.1 : ℝ) - (siteVec (sparseSite Sp v w)).1| ≤ M)
    (h2 : |(cc.2 : ℝ) - (siteVec (sparseSite Sp v w)).2| ≤ M)
    (hsp : M + Rb + ((ty.box + D.margin : ℕ) : ℝ) + 2 ≤ 100 * ((tR : ℝ) + 1))
    (hsame : ∀ c' : ℤ × ℤ, |(c'.1 : ℝ) - cc.1| ≤ Rb → |(c'.2 : ℝ) - cc.2| ≤ Rb →
      c' ∉ RealizedAccess.testCells D I o ty (sparseSite Sp v w))
    {q : I.Coord} (hq : RealizedAccess.cell I o q ∈ cellBox cc Rb) :
    q ∉ RealizedAccess.observed D I o ty Sp v := by
  rintro ⟨-, w', hw'⟩
  obtain ⟨hb1, hb2⟩ := mem_cellBox.1 hq
  have hb1' : |((RealizedAccess.cell I o q).1 : ℝ) - cc.1| ≤ Rb := by
    have : (((RealizedAccess.cell I o q).1 - cc.1 : ℤ) : ℝ) =
        ((RealizedAccess.cell I o q).1 : ℝ) - cc.1 := by push_cast; ring
    rw [← this]; exact_mod_cast hb1
  have hb2' : |((RealizedAccess.cell I o q).2 : ℝ) - cc.2| ≤ Rb := by
    have : (((RealizedAccess.cell I o q).2 - cc.2 : ℤ) : ℝ) =
        ((RealizedAccess.cell I o q).2 : ℝ) - cc.2 := by push_cast; ring
    rw [← this]; exact_mod_cast hb2
  obtain ⟨e1, e2⟩ := siteVec_sparse_rel Sp v w w'
  have hSpR : ((Sp : ℕ) : ℝ) = 200 * ((tR : ℝ) + 1) := by rw [hSp]; push_cast; ring
  have hbox := mem_cellBox.1 hw'.1
  have hx1 : |((RealizedAccess.cell I o q).1 : ℝ) - (siteVec (sparseSite Sp v w')).1| ≤
      ((ty.box + D.margin : ℕ) : ℝ) := by
    have : (((RealizedAccess.cell I o q).1 - (siteVec (sparseSite Sp v w')).1 : ℤ) : ℝ) =
        ((RealizedAccess.cell I o q).1 : ℝ) - (siteVec (sparseSite Sp v w')).1 := by push_cast; ring
    rw [← this]; exact_mod_cast hbox.1
  have hx2 : |((RealizedAccess.cell I o q).2 : ℝ) - (siteVec (sparseSite Sp v w')).2| ≤
      ((ty.box + D.margin : ℕ) : ℝ) := by
    have : (((RealizedAccess.cell I o q).2 - (siteVec (sparseSite Sp v w')).2 : ℤ) : ℝ) =
        ((RealizedAccess.cell I o q).2 : ℝ) - (siteVec (sparseSite Sp v w')).2 := by push_cast; ring
    rw [← this]; exact_mod_cast hbox.2
  rw [e1] at hx1
  rw [e2] at hx2
  have hB0 : (0 : ℝ) ≤ ((ty.box + D.margin : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (Rb : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at h1 h2 hb1' hb2' hx1 hx2
  rcases lt_trichotomy (siteCoord w' 0 - siteCoord w 0) 0 with h0 | h0 | h0
  · have h0' : (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt h0
    have : ((Sp : ℕ) : ℝ) * ((siteCoord w' 0 - siteCoord w 0 : ℤ) : ℝ) ≤ -((Sp : ℕ) : ℝ) := by
      nlinarith
    linarith [hx1.1, hx1.2]
  · rcases lt_trichotomy (siteCoord w' 1 - siteCoord w 1) 0 with h1' | h1' | h1'
    · have h1'' : (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt h1'
      have : ((Sp : ℕ) : ℝ) * ((siteCoord w' 1 - siteCoord w 1 : ℤ) : ℝ) ≤ -((Sp : ℕ) : ℝ) := by
        nlinarith
      linarith [hx2.1, hx2.2]
    · have hsv : siteVec (sparseSite Sp v w') = siteVec (sparseSite Sp v w) := by
        rw [siteVec_sparseSite, siteVec_sparseSite]
        have a0 : siteCoord w' 0 = siteCoord w 0 := by omega
        have a1 : siteCoord w' 1 = siteCoord w 1 := by omega
        rw [a0, a1]
      have hT : RealizedAccess.testCells D I o ty (sparseSite Sp v w') =
          RealizedAccess.testCells D I o ty (sparseSite Sp v w) := by
        unfold RealizedAccess.testCells
        rw [hsv]
      rw [hT] at hw'
      exact hsame _ (by rw [abs_le]; exact ⟨hb1'.1, hb1'.2⟩) (by rw [abs_le]; exact ⟨hb2'.1, hb2'.2⟩)
        hw'
    · have h1'' : (1 : ℝ) ≤ (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) := by exact_mod_cast h1'
      have : ((Sp : ℕ) : ℝ) ≤ ((Sp : ℕ) : ℝ) * ((siteCoord w' 1 - siteCoord w 1 : ℤ) : ℝ) := by
        nlinarith
      linarith [hx2.1, hx2.2]
  · have h0' : (1 : ℝ) ≤ (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) := by exact_mod_cast h0
    have : ((Sp : ℕ) : ℝ) ≤ ((Sp : ℕ) : ℝ) * ((siteCoord w' 0 - siteCoord w 0 : ℤ) : ℝ) := by
      nlinarith
    linarith [hx1.1, hx1.2]

theorem testCells_level (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    {c' : ℤ × ℤ} (h : c' ∈ RealizedAccess.testCells D I o ty z) :
    (ty.slabLow : ℝ) - ((D.margin : ℝ) + 2) * (aH I o + bH I o) ≤
        aH I o * ((c'.1 : ℝ) - (siteVec z).1) + bH I o * ((c'.2 : ℝ) - (siteVec z).2) ∧
      aH I o * ((c'.1 : ℝ) - (siteVec z).1) + bH I o * ((c'.2 : ℝ) - (siteVec z).2) ≤
        (ty.slabHigh : ℝ) + ((D.margin : ℝ) + 2) * (aH I o + bH I o) := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨-, hlo, hhi⟩ := h
  have hlo' := hlo
  have hhi' := hhi
  simp only [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
    show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
    abs_of_pos ha, abs_of_pos hb] at hlo' hhi'
  push_cast at hlo' hhi'
  constructor <;> linarith

/-- Near an entry exterior cell, the own halo is missed below its band. -/
theorem sameSite_entry (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    {cc : ℤ × ℤ} {Rb : ℕ}
    (hlev : aH I o * ((cc.1 : ℝ) - (siteVec z).1) + bH I o * ((cc.2 : ℝ) - (siteVec z).2) ≤
      (ty.slabLow : ℝ) - armK D I * (aH I o + bH I o))
    (hR : (Rb : ℝ) + 5 ≤ 100 * (8 * (I.plan.H : ℝ) + 21)) :
    ∀ c' : ℤ × ℤ, |(c'.1 : ℝ) - cc.1| ≤ Rb → |(c'.2 : ℝ) - cc.2| ≤ Rb →
      c' ∉ RealizedAccess.testCells D I o ty z := by
  intro c' h1 h2 hmem
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hlo, -⟩ := testCells_level D I o ty z hmem
  rw [abs_le] at h1 h2
  have m1 : aH I o * ((c'.1 : ℝ) - (siteVec z).1) ≤ aH I o * ((cc.1 : ℝ) - (siteVec z).1 + Rb) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have m2 : bH I o * ((c'.2 : ℝ) - (siteVec z).2) ≤ bH I o * ((cc.2 : ℝ) - (siteVec z).2 + Rb) :=
    mul_le_mul_of_nonneg_left (by linarith) hb.le
  have hK : armK D I = (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21) := rfl
  have hpos : 0 < (100 * (8 * (I.plan.H : ℝ) + 21) - 2 - Rb) * (aH I o + bH I o) :=
    mul_pos (by linarith) (by linarith)
  rw [hK] at hlev
  nlinarith

/-- Near an exit exterior cell, the own halo is missed above its band. -/
theorem sameSite_exit (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    {cc : ℤ × ℤ} {Rb : ℕ}
    (hlev : (ty.slabHigh : ℝ) + armK D I * (aH I o + bH I o) - (aH I o + bH I o) ≤
      aH I o * ((cc.1 : ℝ) - (siteVec z).1) + bH I o * ((cc.2 : ℝ) - (siteVec z).2))
    (hR : (Rb : ℝ) + 5 ≤ 100 * (8 * (I.plan.H : ℝ) + 21)) :
    ∀ c' : ℤ × ℤ, |(c'.1 : ℝ) - cc.1| ≤ Rb → |(c'.2 : ℝ) - cc.2| ≤ Rb →
      c' ∉ RealizedAccess.testCells D I o ty z := by
  intro c' h1 h2 hmem
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨-, hhi⟩ := testCells_level D I o ty z hmem
  rw [abs_le] at h1 h2
  have m1 : aH I o * ((cc.1 : ℝ) - (siteVec z).1 - Rb) ≤ aH I o * ((c'.1 : ℝ) - (siteVec z).1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have m2 : bH I o * ((cc.2 : ℝ) - (siteVec z).2 - Rb) ≤ bH I o * ((c'.2 : ℝ) - (siteVec z).2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb.le
  have hK : armK D I = (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21) := rfl
  have hpos : 0 < (100 * (8 * (I.plan.H : ℝ) + 21) - 3 - Rb) * (aH I o + bH I o) :=
    mul_pos (by linarith) (by linarith)
  rw [hK] at hlev
  nlinarith

/-- A merged sample agrees with its first sample on a neighbourhood whose cells are unobserved. -/
theorem neighborhood_merge_agree (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (x y : I.Ω) {cc : ℤ × ℤ} {Rb : ℕ}
    (hbox : ∀ q : I.Coord, RealizedAccess.cell I o q ∈ cellBox cc Rb →
      q ∉ RealizedAccess.observed D I o ty Sp v) :
    ∀ q ∈ RealizedAccess.neighborhood I o Rb cc,
      withPhases I π x q = withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y) q := by
  rintro q (⟨hc, -⟩ | ⟨k, -, rfl⟩)
  · exact (merge_eq_of_not_observed D I o ty Sp v π x y (hbox q hc)).symm
  · rfl

theorem exteriorClock_merge_eq (D D' : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (x y : I.Ω) (l : RoadLabel) (base sign : ℝ) (z : Site) :
    PilotCorridors.exteriorClock D' I o l base sign z
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)) =
      PilotCorridors.exteriorClock D' I o l base sign z (withPhases I π x) := by
  unfold PilotCorridors.exteriorClock
  rw [merge_displacement_eq]

/-! ### Transport of the exterior vertex and its gauge -/

section Transport

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem axis_track (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (x₀ : I.Ω)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x₀) u -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x₀)) -
        (RealizedAccess.road I o ℓ x₀).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000) :
    ∀ u, |PilotAccess.meshV I o (walkPoint (RealizedAccess.road I o ℓ x₀) u) (PilotAccess.labAxis ℓ) -
      PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x₀))
        (PilotAccess.labAxis ℓ) - (RealizedAccess.road I o ℓ x₀).1.2 u| ≤ 1 / 10 := by
  intro u
  have h := Recipes.Integrator.LinkCoding.MomentEstimates.tracking_components I o
    (RealizedAccess.road I o ℓ x₀) (Gauges.displacement I (RealizedAccess.copy I o ℓ) x₀)
    (Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ)) (PilotAccess.labAxis ℓ)
    (PilotAccess.comparisonFrame_copyDirection I o ℓ) _ htr u (PilotAccess.labAxis ℓ)
  have h2 := h.trans (Recipes.Integrator.LinkCoding.MomentEstimates.twice_tracking_radius_le I)
  simpa only [Pi.single_eq_same, mul_one] using h2

/-- **Transport of the entry exterior vertex and its gauge** between two samples agreeing on a
neighbourhood of a cell at the exterior point. -/
theorem entry_transport (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (ty : TestType) (z : Site) (cc : ℤ × ℤ) (Rb : ℕ)
    (hRb : 4 * (Improvement.phasedRadius I : ℝ) + 30 ≤ Rb)
    (hnear : shiftLabel ty.incoming z ∈ nearLabels 0 cc) {x₀ x₁ : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o Rb cc, x₀ q = x₁ q)
    (hclock : PilotCorridors.exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z
        x₁ = PilotCorridors.exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z x₀)
    (hcen : |PilotCorridors.exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z x₀ -
      RealizedAccess.centerLevel I o (shiftLabel ty.incoming z) cc x₀| ≤ 1)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o (shiftLabel ty.incoming z)) x₀)) -
        (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o (shiftLabel ty.incoming z)))‖ ≤
        (I.plan.g.s : ℝ) / 1000) :
    (RealizedAccess.road I o (shiftLabel ty.incoming z) x₁).1.1
        (RealizedAccess.exterior D I o ty z false x₁) =
      (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.1
        (RealizedAccess.exterior D I o ty z false x₀) ∧
    RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₁
        ((RealizedAccess.exterior D I o ty z false x₁ : ℤ) : ℝ) =
      RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₀
        ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ) := by
  have hpR := PilotAccess.phasedRadius_ge I
  obtain ⟨u, hu⟩ : ∃ u, PilotCorridors.exteriorClock D I o (shiftLabel ty.incoming z)
      (ty.slabLow : ℝ) (-1) z x₀ = u := ⟨_, rfl⟩
  rw [hu] at hclock hcen
  have ha₀ : |(u - 3) - RealizedAccess.centerLevel I o (shiftLabel ty.incoming z) cc x₀| ≤ 4 := by
    rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2]
  have hb₀ : |(u + 3) - RealizedAccess.centerLevel I o (shiftLabel ty.incoming z) cc x₀| ≤ 4 := by
    rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2]
  obtain ⟨d, hw⟩ := PilotAccess.windowShift_near I hdiv hfine o cc hnear (Nat.zero_le Rb) hagree
    (show u - 3 < u + 3 by linarith) ha₀ hb₀ (by push_cast; linarith)
  have hcut := hw.cutParameter_eq (t := u) (by linarith) (by linarith)
  have hext : RealizedAccess.exterior D I o ty z false x₁ =
      RealizedAccess.exterior D I o ty z false x₀ + d := by
    rw [PilotCorridors.exterior_false_eq, PilotCorridors.exterior_false_eq, hclock, hu, hcut]
    exact Int.floor_add_intCast _ _
  have he₀ : RealizedAccess.exterior D I o ty z false x₀ =
      ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) u⌋ := by
    rw [PilotCorridors.exterior_false_eq, hu]
  have hk1 : ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) (u - 3)⌋ ≤
      RealizedAccess.exterior D I o ty z false x₀ := by
    rw [he₀]
    exact Int.floor_mono (P1.cutParameter_mono _ (by linarith))
  have hk2 : RealizedAccess.exterior D I o ty z false x₀ ≤
      ⌈P1.lastParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) (u + 3)⌉ := by
    rw [he₀]
    exact (Int.floor_le_ceil _).trans
      (Int.ceil_mono (P1.cutParameter_le_lastParameter _ (by linarith)))
  refine ⟨by rw [hext]; exact hw.pos _ hk1 hk2, ?_⟩
  -- the clock at the exterior parameter
  have hax := axis_track I o (shiftLabel ty.incoming z) x₀ htr
  have hcl1 : (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ) ≤ u := by
    rw [he₀]; exact PilotCorridors.clock_floor_cutParameter_le _ _
  have hcl2 : u - 1 ≤ (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ) := by
    rw [he₀]
    have hfl := Int.lt_floor_add_one
      (cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) u)
    have h1 := PilotAccess.clock_le_of_track I hfine o hax
      (u := ((⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) u⌋ : ℤ) : ℝ))
      (v := cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀) u)
      (Int.floor_le _) (by linarith)
    rw [P1.clock_cutParameter] at h1
    linarith
  obtain ⟨i, hi⟩ : ∃ i, ⌊(RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ)⌋ = i := ⟨_, rfl⟩
  have hi1 := Int.floor_le ((RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ))
  have hi2 := Int.lt_floor_add_one ((RealizedAccess.road I o (shiftLabel ty.incoming z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ))
  rw [hi] at hi1 hi2
  have hG : ∀ j : ℤ, |(j : ℝ) - RealizedAccess.centerLevel I o (shiftLabel ty.incoming z) cc x₀| ≤ 4 →
      RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₁ j =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₀ j :=
    fun j hj => (PilotAccess.phasedGauge_label_agree hPF hp hMoment hμ I hdiv o cc hnear hagree hj
      (Nat.zero_le _) (by push_cast; linarith)).symm
  have henv := fun k hk1 hk2 => PilotAccess.env_agree_near I hdiv hfine o cc hnear hagree htr ha₀ hb₀
    (by push_cast; linarith) k hk1 hk2
  have hgs := PilotAccess.interpolatedGauge_shift I.f.h hw henv
    (G := RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₀)
    (G' := RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₁)
    (u := ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ))
    (by rw [hi]; linarith) (by rw [hi]; linarith)
    (by rw [hi]; apply hG; rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2])
    (by rw [hi]; apply hG; push_cast; rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2])
  show P2.interpolatedGauge I.f.h (RealizedAccess.environment I o x₁)
      (RealizedAccess.road I o (shiftLabel ty.incoming z) x₁)
      (RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₁)
      ((RealizedAccess.exterior D I o ty z false x₁ : ℤ) : ℝ) =
    P2.interpolatedGauge I.f.h (RealizedAccess.environment I o x₀)
      (RealizedAccess.road I o (shiftLabel ty.incoming z) x₀)
      (RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.incoming z) x₀)
      ((RealizedAccess.exterior D I o ty z false x₀ : ℤ) : ℝ)
  rw [hext, Int.cast_add]
  exact hgs

/-- **Transport of the exit exterior vertex and its gauge** between two samples agreeing on a
neighbourhood of a cell at the exterior point. -/
theorem exit_transport (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (ty : TestType) (z : Site) (cc : ℤ × ℤ) (Rb : ℕ)
    (hRb : 4 * (Improvement.phasedRadius I : ℝ) + 30 ≤ Rb)
    (hnear : shiftLabel ty.outgoing z ∈ nearLabels 0 cc) {x₀ x₁ : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o Rb cc, x₀ q = x₁ q)
    (hclock : PilotCorridors.exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z
        x₁ = PilotCorridors.exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z x₀)
    (hcen : |PilotCorridors.exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z x₀ -
      RealizedAccess.centerLevel I o (shiftLabel ty.outgoing z) cc x₀| ≤ 1)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o (shiftLabel ty.outgoing z)) x₀)) -
        (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o (shiftLabel ty.outgoing z)))‖ ≤
        (I.plan.g.s : ℝ) / 1000) :
    (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₁).1.1
        (RealizedAccess.exterior D I o ty z true x₁) =
      (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.1
        (RealizedAccess.exterior D I o ty z true x₀) ∧
    RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₁
        ((RealizedAccess.exterior D I o ty z true x₁ : ℤ) : ℝ) =
      RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₀
        ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ) := by
  have hpR := PilotAccess.phasedRadius_ge I
  obtain ⟨u, hu⟩ : ∃ u, PilotCorridors.exteriorClock D I o (shiftLabel ty.outgoing z)
      (ty.slabHigh : ℝ) 1 z x₀ = u := ⟨_, rfl⟩
  rw [hu] at hclock hcen
  have ha₀ : |(u - 3) - RealizedAccess.centerLevel I o (shiftLabel ty.outgoing z) cc x₀| ≤ 4 := by
    rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2]
  have hb₀ : |(u + 3) - RealizedAccess.centerLevel I o (shiftLabel ty.outgoing z) cc x₀| ≤ 4 := by
    rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2]
  obtain ⟨d, hw⟩ := PilotAccess.windowShift_near I hdiv hfine o cc hnear (Nat.zero_le Rb) hagree
    (show u - 3 < u + 3 by linarith) ha₀ hb₀ (by push_cast; linarith)
  have hcut := hw.cutParameter_eq (t := u) (by linarith) (by linarith)
  have hext : RealizedAccess.exterior D I o ty z true x₁ =
      RealizedAccess.exterior D I o ty z true x₀ + d := by
    rw [PilotCorridors.exterior_true_eq, PilotCorridors.exterior_true_eq, hclock, hu, hcut]
    exact Int.ceil_add_intCast _ _
  have he₀ : RealizedAccess.exterior D I o ty z true x₀ =
      ⌈cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) u⌉ := by
    rw [PilotCorridors.exterior_true_eq, hu]
  have hk1 : ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) (u - 3)⌋ ≤
      RealizedAccess.exterior D I o ty z true x₀ := by
    rw [he₀]
    exact (Int.floor_le_ceil _).trans (Int.ceil_mono (P1.cutParameter_mono _ (by linarith)))
  have hk2 : RealizedAccess.exterior D I o ty z true x₀ ≤
      ⌈P1.lastParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) (u + 3)⌉ := by
    rw [he₀]
    exact Int.ceil_mono (P1.cutParameter_le_lastParameter _ (by linarith))
  refine ⟨by rw [hext]; exact hw.pos _ hk1 hk2, ?_⟩
  -- the clock at the exterior parameter
  have hax := axis_track I o (shiftLabel ty.outgoing z) x₀ htr
  have hcl1 : (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ) ≤ u + 1 := by
    rw [he₀]
    have hcl := Int.ceil_lt_add_one
      (cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) u)
    have h1 := PilotAccess.clock_le_of_track I hfine o hax
      (u := cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) u)
      (v := ((⌈cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀) u⌉ : ℤ) : ℝ))
      (Int.le_ceil _) (by linarith)
    rw [P1.clock_cutParameter] at h1
    exact h1
  have hcl2 : u ≤ (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ) := by
    rw [he₀]; exact PilotCorridors.le_clock_ceil_cutParameter _ _
  obtain ⟨i, hi⟩ : ∃ i, ⌊(RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ)⌋ = i := ⟨_, rfl⟩
  have hi1 := Int.floor_le ((RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ))
  have hi2 := Int.lt_floor_add_one ((RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀).1.2
      ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ))
  rw [hi] at hi1 hi2
  have hG : ∀ j : ℤ, |(j : ℝ) - RealizedAccess.centerLevel I o (shiftLabel ty.outgoing z) cc x₀| ≤ 4 →
      RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₁ j =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₀ j :=
    fun j hj => (PilotAccess.phasedGauge_label_agree hPF hp hMoment hμ I hdiv o cc hnear hagree hj
      (Nat.zero_le _) (by push_cast; linarith)).symm
  have henv := fun k hk1 hk2 => PilotAccess.env_agree_near I hdiv hfine o cc hnear hagree htr ha₀ hb₀
    (by push_cast; linarith) k hk1 hk2
  have hgs := PilotAccess.interpolatedGauge_shift I.f.h hw henv
    (G := RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₀)
    (G' := RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₁)
    (u := ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ))
    (by rw [hi]; linarith) (by rw [hi]; linarith)
    (by rw [hi]; apply hG; rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2])
    (by rw [hi]; apply hG; push_cast; rw [abs_le] at hcen ⊢; constructor <;> linarith [hcen.1, hcen.2])
  show P2.interpolatedGauge I.f.h (RealizedAccess.environment I o x₁)
      (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₁)
      (RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₁)
      ((RealizedAccess.exterior D I o ty z true x₁ : ℤ) : ℝ) =
    P2.interpolatedGauge I.f.h (RealizedAccess.environment I o x₀)
      (RealizedAccess.road I o (shiftLabel ty.outgoing z) x₀)
      (RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel ty.outgoing z) x₀)
      ((RealizedAccess.exterior D I o ty z true x₀ : ℤ) : ℝ)
  rw [hext, Int.cast_add]
  exact hgs

end Transport

/-- Every road of the template world tracks its nominal line at fixed phases, almost surely. -/
theorem ae_tracking_all {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ x ∂I.Q F, ∀ (f : Fin 2) (k : ℤ) (u : ℝ), ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o ⟨f, k⟩ (withPhases I π x)) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o ⟨f, k⟩) (withPhases I π x))) -
        (RealizedAccess.road I o ⟨f, k⟩ (withPhases I π x)).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ⟨f, k⟩))‖ ≤
      (I.plan.g.s : ℝ) / 1000 := by
  rw [ae_all_iff]
  intro f
  rw [ae_all_iff]
  intro k
  exact PilotAccess.ae_tracking_template I π o ⟨f, k⟩ hPF

/-! ### The assembled exterior vertex -/

section Assembly

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The exterior vertex and its gauge on a merged sample** equal those of its first sample, when
the latter's roads track their nominal lines. -/
theorem exterior_vertex_merge_of (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + ((4 * Improvement.phasedRadius I + 30 : ℕ) : ℝ) +
      (((Closure.sourceType I.plan.g o Q i).box + D.margin : ℕ) : ℝ) + 3 ≤ 100 * ((tR : ℝ) + 1))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω)
    (htr : ∀ (f : Fin 2) (k : ℤ) (u : ℝ), ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o ⟨f, k⟩ (withPhases I π x)) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o ⟨f, k⟩) (withPhases I π x))) -
        (RealizedAccess.road I o ⟨f, k⟩ (withPhases I π x)).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ⟨f, k⟩))‖ ≤
      (I.plan.g.s : ℝ) / 1000) :
    have ω := withPhases I π
      (merge (RealizedAccess.observed D I o (Closure.sourceType I.plan.g o Q i) Sp v)ᶜ x y)
    have ω₀ := withPhases I π x
    ∀ (w : Site) (out : Bool),
      have z := sparseSite Sp v w
      have l := shiftLabel (if out then (Closure.sourceType I.plan.g o Q i).outgoing
        else (Closure.sourceType I.plan.g o Q i).incoming) z
      (RealizedAccess.road I o l ω).1.1
          (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z out ω) =
        (RealizedAccess.road I o l ω₀).1.1
          (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z out ω₀) ∧
      RealizedAccess.gauge hPF hp hMoment hμ I o l ω
          ((RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z out ω : ℤ) : ℝ) =
        RealizedAccess.gauge hPF hp hMoment hμ I o l ω₀
          ((RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z out ω₀ : ℤ) : ℝ) := by
  intro ω ω₀ w out z l
  have hpR := PilotAccess.phasedRadius_ge I
  have hH0 : (0 : ℝ) ≤ (I.plan.H : ℝ) := Nat.cast_nonneg _
  have hRb5 : ((4 * Improvement.phasedRadius I + 30 : ℕ) : ℝ) + 5 ≤
      100 * (8 * (I.plan.H : ℝ) + 21) := by
    unfold Improvement.phasedRadius
    push_cast
    linarith
  have hRb : 4 * (Improvement.phasedRadius I : ℝ) + 30 ≤
      ((4 * Improvement.phasedRadius I + 30 : ℕ) : ℝ) := by push_cast; linarith
  cases out
  · obtain ⟨cc, hnear, hcen, hlev, hc1, hc2⟩ := entry_center D I hdiv o Q i (sparseSite Sp v w) π x
    have hbox : ∀ q : I.Coord, RealizedAccess.cell I o q ∈
        cellBox cc (4 * Improvement.phasedRadius I + 30) →
        q ∉ RealizedAccess.observed D I o (Closure.sourceType I.plan.g o Q i) Sp v :=
      fun q hq => box_not_observed D I o _ Sp v tR hSp w hc1 hc2 (by linarith)
        (sameSite_entry D I o _ _ hlev hRb5) hq
    have hagree := neighborhood_merge_agree D I o _ Sp v π x y hbox
    exact entry_transport hPF hp hMoment hμ D I hdiv hfine o _ (sparseSite Sp v w) cc _ hRb hnear
      hagree (exteriorClock_merge_eq D D I o _ Sp v π x y _ _ _ _) hcen
      (htr (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).family
        (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index)
  · obtain ⟨cc, hnear, hcen, hlev, hc1, hc2⟩ := exit_center D I hdiv o Q i (sparseSite Sp v w) π x
    have hbox : ∀ q : I.Coord, RealizedAccess.cell I o q ∈
        cellBox cc (4 * Improvement.phasedRadius I + 30) →
        q ∉ RealizedAccess.observed D I o (Closure.sourceType I.plan.g o Q i) Sp v :=
      fun q hq => box_not_observed D I o _ Sp v tR hSp w hc1 hc2 (by linarith)
        (sameSite_exit D I o _ _ hlev hRb5) hq
    have hagree := neighborhood_merge_agree D I o _ Sp v π x y hbox
    exact exit_transport hPF hp hMoment hμ D I hdiv hfine o _ (sparseSite Sp v w) cc _ hRb hnear
      hagree (exteriorClock_merge_eq D D I o _ Sp v π x y _ _ _ _) hcen
      (htr (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).family
        (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index)

end Assembly

/-- The source spacing exceeds the exterior arm, the transport neighbourhood and the halo box. -/
theorem exterior_spacing_of (I : Run P p S) (o : Fin 2) (D : AccessDesign) (Q : ℕ) (t : Fin D.τ)
    (hbox : (D.type t).box = 4 * Q + 100) (hmargin : D.margin = 100 * (8 * I.plan.H + 21))
    (hwin : D.window = Closure.cutWindow I.plan.H * Closure.exteriorGeometryFactor I.plan.g o)
    (hsupp : 4 * Improvement.phasedRadius I + 30 ≤ D.supportRadius) :
    armM D I o Q + ((4 * Improvement.phasedRadius I + 30 : ℕ) : ℝ) +
      (((D.type t).box + D.margin : ℕ) : ℝ) + 3 ≤
      100 * ((RealizedAccess.testRadius D I.plan.H : ℝ) + 1) := by
  have hle := Finset.le_sup (f := fun t : Fin D.τ => (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  have hT : 100 * D.window + D.margin + D.supportRadius + (D.type t).box + 10 ≤
      RealizedAccess.testRadius D I.plan.H := by
    unfold RealizedAccess.testRadius RealizedAccess.envelopeRadius
    omega
  have hTR : 100 * (D.window : ℝ) + (D.margin : ℝ) + (D.supportRadius : ℝ) + ((D.type t).box : ℝ) +
      10 ≤ (RealizedAccess.testRadius D I.plan.H : ℝ) := by exact_mod_cast hT
  have hsuppR : ((4 * Improvement.phasedRadius I + 30 : ℕ) : ℝ) ≤ (D.supportRadius : ℝ) := by
    exact_mod_cast hsupp
  have hF1 : (1 : ℝ) ≤ (Closure.exteriorGeometryFactor I.plan.g o : ℝ) := by
    exact_mod_cast Closure.one_le_exteriorGeometryFactor I.plan.g o
  have hρ := rhoH_le_factor I o
  have hρ0 : (0 : ℝ) ≤ rhoH I o := le_trans zero_le_one (one_le_rhoH I o)
  have hH0 : (0 : ℝ) ≤ (I.plan.H : ℝ) := Nat.cast_nonneg _
  have hWR : (D.window : ℝ) = 1000 * (8 * (I.plan.H : ℝ) + 21) *
      (Closure.exteriorGeometryFactor I.plan.g o : ℝ) := by
    rw [hwin, Closure.cutWindow]; push_cast; ring
  have hMR : (D.margin : ℝ) = 100 * (8 * (I.plan.H : ℝ) + 21) := by
    rw [hmargin]; push_cast; ring
  have hBR : ((D.type t).box : ℝ) = 4 * (Q : ℝ) + 100 := by
    rw [hbox]; push_cast; ring
  have hK : armK D I = 200 * (8 * (I.plan.H : ℝ) + 21) := by
    unfold armK; rw [hMR]; ring
  have harm : (armK D I + 12) * (1 + rhoH I o) ≤ (D.window : ℝ) := by
    rw [hK, hWR]
    have h1 : (200 * (8 * (I.plan.H : ℝ) + 21) + 12) * (1 + rhoH I o) ≤
        (200 * (8 * (I.plan.H : ℝ) + 21) + 12) *
          (1 + 2 * (Closure.exteriorGeometryFactor I.plan.g o : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hcast : (((D.type t).box + D.margin : ℕ) : ℝ) = ((D.type t).box : ℝ) + (D.margin : ℝ) := by
    push_cast; ring
  rw [hcast]
  unfold armM
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ (D.window : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem exterior_spacing_source (I : Run P p S) (o : Fin 2) (m : ℕ)
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ) :
    armM (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
        (10000 * (Closure.candidateRadius I.plan.H m + 1)) +
      ((4 * Improvement.phasedRadius I + 30 : ℕ) : ℝ) +
      ((((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).box +
        (Closure.sourceDesign p I.plan.g o I.plan.H m).margin : ℕ) : ℝ) + 3 ≤
    100 * ((RealizedAccess.testRadius (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H : ℝ) +
      1) :=
  exterior_spacing_of I o _ _ t rfl rfl rfl (by
    show 4 * Improvement.phasedRadius I + 30 ≤
      100 * (8 * I.plan.H + 20 + 4 + Closure.cutWindow I.plan.H + 1)
    unfold Improvement.phasedRadius Closure.cutWindow
    omega)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
