/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.HFacePositions
import Mathlib.Tactic

/-! # Exterior detours to the h-face exterior vertices

At fixed phases, on the event where every comparison road and wall tracks its nominal line
(`ae_tracked`), every sparse site `z` has an entry route from its south-west portal (near
`z − (h, h)`, `h = Sp/2`) to the entry exterior vertex `X`, and an exit route from the exit exterior
vertex `Y` to its north-east portal (near `z + (h, h)`). Each route is one digital segment
(`exists_walk_cellCoord_near`): its cell coordinates stay in the box spanned by its endpoints, up to
`1/25`.
* The entry box lies below and to the left of `X`, so its h-levels are at most `X`'s, which is
  `≈ slabLow − K(a+b)`, far below the slab band of `z`'s halo (`entry_position`). The exit box lies
  above `Y`, far above the band.
* Both boxes lie within `h − R − 1` of `z` in each coordinate (`armM ≪ h`), so they miss the halo
  box of every other sparse site, `Sp = 2h` away (`notMem_testCells_of_far`).
For the source design the spacing holds for every road geometry, because `Sp` scales with the
exterior geometry factor (`hface_spacing_source`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Halo exclusion by h-level -/

/-- A cell whose h-level relative to the site is below the halo's slab band is not in the halo. -/
theorem notMem_testCells_of_level_lt (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (u : Fin 2 → ℝ)
    (h : aH I o * (u 0 - (siteVec z).1) + bH I o * (u 1 - (siteVec z).2) <
      (ty.slabLow : ℝ) - ((D.margin : ℝ) + 4) * (aH I o + bH I o)) :
    (⌊u 0⌋, ⌊u 1⌋) ∉ RealizedAccess.testCells { D with margin := D.margin + 2 } I o ty z := by
  intro hmem
  have ha := aH_pos I o
  have hb := bH_pos I o
  have hlo : (ty.slabLow : ℝ) - (((D.margin + 2 : ℕ) : ℝ) + 2) * (|aH I o| + |bH I o|) ≤
      ((⌊u 0⌋ - (siteVec z).1 : ℤ) : ℝ) * aH I o + ((⌊u 1⌋ - (siteVec z).2 : ℤ) : ℝ) * bH I o :=
    hmem.2.1
  rw [abs_of_pos ha, abs_of_pos hb] at hlo
  push_cast at hlo
  have f0 := Int.floor_le (u 0)
  have f1 := Int.floor_le (u 1)
  have e0 : ((⌊u 0⌋ : ℝ) - (siteVec z).1) * aH I o ≤ (u 0 - (siteVec z).1) * aH I o :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have e1 : ((⌊u 1⌋ : ℝ) - (siteVec z).2) * bH I o ≤ (u 1 - (siteVec z).2) * bH I o :=
    mul_le_mul_of_nonneg_right (by linarith) hb.le
  linarith only [h, hlo, e0, e1]

/-- A cell whose h-level relative to the site is above the halo's slab band is not in the halo. -/
theorem notMem_testCells_of_level_gt (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (u : Fin 2 → ℝ)
    (h : (ty.slabHigh : ℝ) + ((D.margin : ℝ) + 5) * (aH I o + bH I o) ≤
      aH I o * (u 0 - (siteVec z).1) + bH I o * (u 1 - (siteVec z).2)) :
    (⌊u 0⌋, ⌊u 1⌋) ∉ RealizedAccess.testCells { D with margin := D.margin + 2 } I o ty z := by
  intro hmem
  have ha := aH_pos I o
  have hb := bH_pos I o
  have hhi : ((⌊u 0⌋ - (siteVec z).1 : ℤ) : ℝ) * aH I o +
      ((⌊u 1⌋ - (siteVec z).2 : ℤ) : ℝ) * bH I o ≤
      (ty.slabHigh : ℝ) + (((D.margin + 2 : ℕ) : ℝ) + 2) * (|aH I o| + |bH I o|) :=
    hmem.2.2
  rw [abs_of_pos ha, abs_of_pos hb] at hhi
  push_cast at hhi
  have f0 := Int.lt_floor_add_one (u 0)
  have f1 := Int.lt_floor_add_one (u 1)
  have e0 : (u 0 - 1 - (siteVec z).1) * aH I o < ((⌊u 0⌋ : ℝ) - (siteVec z).1) * aH I o :=
    mul_lt_mul_of_pos_right (by linarith) ha
  have e1 : (u 1 - 1 - (siteVec z).2) * bH I o < ((⌊u 1⌋ : ℝ) - (siteVec z).2) * bH I o :=
    mul_lt_mul_of_pos_right (by linarith) hb
  linarith only [h, hhi, e0, e1]

/-! ### The two routes -/

/-- **The entry route** from a portal near `z − (h, h)` to an exterior vertex below the slab band. -/
theorem entry_route (D : AccessDesign) (I : Run P p S)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site)
    (Pt X : ℤ × ℤ) (h M : ℝ) (hSp : ((Sp : ℕ) : ℝ) = 2 * h)
    (hP0 : |cellCoord I o Pt 0 - (((siteVec (sparseSite Sp v w)).1 : ℝ) - h)| ≤ 5)
    (hP1 : |cellCoord I o Pt 1 - (((siteVec (sparseSite Sp v w)).2 : ℝ) - h)| ≤ 5)
    (hX0 : |cellCoord I o X 0 - (siteVec (sparseSite Sp v w)).1| ≤ M)
    (hX1 : |cellCoord I o X 1 - (siteVec (sparseSite Sp v w)).2| ≤ M)
    (hM : M + ((ty.box + D.margin + 2 : ℕ) : ℝ) + 10 ≤ h)
    (hlev : aH I o * (cellCoord I o X 0 - (siteVec (sparseSite Sp v w)).1) +
        bH I o * (cellCoord I o X 1 - (siteVec (sparseSite Sp v w)).2) ≤
      (ty.slabLow : ℝ) - ((D.margin : ℝ) + 4) * (aH I o + bH I o) - (aH I o + bH I o) / 10) :
    ∃ γ : grid.Walk Pt X, RealizedAccess.exteriorWalk D I o ty Sp v γ := by
  obtain ⟨γ, hγ⟩ := exists_walk_cellCoord_near I o hfine Pt X
  refine ⟨γ, fun k hk w' => ?_⟩
  have ha := aH_pos I o
  have hb := bH_pos I o
  rw [abs_le] at hP0 hP1 hX0 hX1
  have hR0 : (0 : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPX0 : cellCoord I o Pt 0 ≤ cellCoord I o X 0 := by linarith
  have hPX1 : cellCoord I o Pt 1 ≤ cellCoord I o X 1 := by linarith
  obtain ⟨l0, u0⟩ := hγ k hk 0
  obtain ⟨l1, u1⟩ := hγ k hk 1
  rw [min_eq_left hPX0] at l0
  rw [max_eq_right hPX0] at u0
  rw [min_eq_left hPX1] at l1
  rw [max_eq_right hPX1] at u1
  obtain ⟨e1, e2⟩ := siteVec_sparse_rel Sp v w w'
  show (⌊cellCoord I o (γ.getVert k) 0⌋, ⌊cellCoord I o (γ.getVert k) 1⌋) ∉ _
  have hS : 0 ≤ ((Sp : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases lt_trichotomy (siteCoord w' 0 - siteCoord w 0) 0 with h0 | h0 | h0
  · have h0' : (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt h0
    apply notMem_testCells_of_far
    left; right
    rw [e1]
    linarith only [hSp, hP0.1, hX0.1, hX0.2, hM, l0, mul_le_mul_of_nonneg_left h0' hS]
  · rcases lt_trichotomy (siteCoord w' 1 - siteCoord w 1) 0 with h1 | h1 | h1
    · have h1' : (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt h1
      apply notMem_testCells_of_far
      right; right
      rw [e2]
      linarith only [hSp, hP1.1, hX0.1, hX0.2, hM, l1, mul_le_mul_of_nonneg_left h1' hS]
    · apply notMem_testCells_of_level_lt
      rw [e1, e2, h0, h1]
      push_cast
      simp only [mul_zero, add_zero]
      have q0 : aH I o * (cellCoord I o (γ.getVert k) 0 - (siteVec (sparseSite Sp v w)).1) ≤
          aH I o * (cellCoord I o X 0 + 1 / 25 - (siteVec (sparseSite Sp v w)).1) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      have q1 : bH I o * (cellCoord I o (γ.getVert k) 1 - (siteVec (sparseSite Sp v w)).2) ≤
          bH I o * (cellCoord I o X 1 + 1 / 25 - (siteVec (sparseSite Sp v w)).2) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.le
      linarith only [hlev, ha, hb, q0, q1]
    · have h1' : (1 : ℝ) ≤ (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) := by
        exact_mod_cast h1
      apply notMem_testCells_of_far
      right; left
      rw [e2]
      linarith only [hR0, hSp, hX0.1, hX0.2, hX1.2, hM, u1, mul_le_mul_of_nonneg_left h1' hS]
  · have h0' : (1 : ℝ) ≤ (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) := by exact_mod_cast h0
    apply notMem_testCells_of_far
    left; left
    rw [e1]
    linarith only [hR0, hSp, hX0.1, hX0.2, hM, u0, mul_le_mul_of_nonneg_left h0' hS]

/-- **The exit route** from an exterior vertex above the slab band to a portal near `z + (h, h)`. -/
theorem exit_route (D : AccessDesign) (I : Run P p S)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site)
    (Y Pt : ℤ × ℤ) (h M : ℝ) (hSp : ((Sp : ℕ) : ℝ) = 2 * h)
    (hP0 : |cellCoord I o Pt 0 - (((siteVec (sparseSite Sp v w)).1 : ℝ) + h)| ≤ 5)
    (hP1 : |cellCoord I o Pt 1 - (((siteVec (sparseSite Sp v w)).2 : ℝ) + h)| ≤ 5)
    (hY0 : |cellCoord I o Y 0 - (siteVec (sparseSite Sp v w)).1| ≤ M)
    (hY1 : |cellCoord I o Y 1 - (siteVec (sparseSite Sp v w)).2| ≤ M)
    (hM : M + ((ty.box + D.margin + 2 : ℕ) : ℝ) + 10 ≤ h)
    (hlev : (ty.slabHigh : ℝ) + ((D.margin : ℝ) + 5) * (aH I o + bH I o) +
        (aH I o + bH I o) / 10 ≤
      aH I o * (cellCoord I o Y 0 - (siteVec (sparseSite Sp v w)).1) +
        bH I o * (cellCoord I o Y 1 - (siteVec (sparseSite Sp v w)).2)) :
    ∃ γ : grid.Walk Y Pt, RealizedAccess.exteriorWalk D I o ty Sp v γ := by
  obtain ⟨γ, hγ⟩ := exists_walk_cellCoord_near I o hfine Y Pt
  refine ⟨γ, fun k hk w' => ?_⟩
  have ha := aH_pos I o
  have hb := bH_pos I o
  rw [abs_le] at hP0 hP1 hY0 hY1
  have hR0 : (0 : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPY0 : cellCoord I o Y 0 ≤ cellCoord I o Pt 0 := by linarith
  have hPY1 : cellCoord I o Y 1 ≤ cellCoord I o Pt 1 := by linarith
  obtain ⟨l0, u0⟩ := hγ k hk 0
  obtain ⟨l1, u1⟩ := hγ k hk 1
  rw [min_eq_left hPY0] at l0
  rw [max_eq_right hPY0] at u0
  rw [min_eq_left hPY1] at l1
  rw [max_eq_right hPY1] at u1
  obtain ⟨e1, e2⟩ := siteVec_sparse_rel Sp v w w'
  show (⌊cellCoord I o (γ.getVert k) 0⌋, ⌊cellCoord I o (γ.getVert k) 1⌋) ∉ _
  have hS : 0 ≤ ((Sp : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases lt_trichotomy (siteCoord w' 0 - siteCoord w 0) 0 with h0 | h0 | h0
  · have h0' : (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt h0
    apply notMem_testCells_of_far
    left; right
    rw [e1]
    linarith only [hR0, hSp, hY0.1, hY0.2, hM, l0, mul_le_mul_of_nonneg_left h0' hS]
  · rcases lt_trichotomy (siteCoord w' 1 - siteCoord w 1) 0 with h1 | h1 | h1
    · have h1' : (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt h1
      apply notMem_testCells_of_far
      right; right
      rw [e2]
      linarith only [hR0, hSp, hY0.1, hY0.2, hY1.1, hM, l1, mul_le_mul_of_nonneg_left h1' hS]
    · apply notMem_testCells_of_level_gt
      rw [e1, e2, h0, h1]
      push_cast
      simp only [mul_zero, add_zero]
      have q0 : aH I o * (cellCoord I o Y 0 - 1 / 25 - (siteVec (sparseSite Sp v w)).1) ≤
          aH I o * (cellCoord I o (γ.getVert k) 0 - (siteVec (sparseSite Sp v w)).1) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      have q1 : bH I o * (cellCoord I o Y 1 - 1 / 25 - (siteVec (sparseSite Sp v w)).2) ≤
          bH I o * (cellCoord I o (γ.getVert k) 1 - (siteVec (sparseSite Sp v w)).2) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.le
      linarith only [hlev, ha, hb, q0, q1]
    · have h1' : (1 : ℝ) ≤ (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) := by
        exact_mod_cast h1
      apply notMem_testCells_of_far
      right; left
      rw [e2]
      linarith only [hSp, hP1.2, hY0.1, hY0.2, hM, u1, mul_le_mul_of_nonneg_left h1' hS]
  · have h0' : (1 : ℝ) ≤ (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) := by exact_mod_cast h0
    apply notMem_testCells_of_far
    left; left
    rw [e1]
    linarith only [hSp, hP0.2, hY0.1, hY0.2, hM, u0, mul_le_mul_of_nonneg_left h0' hS]

/-! ### Every sparse site of a source type -/

/-- **The entry and exit detours of every sparse site** of a source type, at a tracked sample,
under the spacing `armM + R + 10 ≤ h`, `Sp = 2h = 200(tR + 1)`. -/
theorem hface_detours_of (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (D : AccessDesign) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ) (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) + 10 ≤
      100 * ((tR : ℝ) + 1))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (w : Site) :
    (∃ γ : grid.Walk
      (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (portalSW w).1
          (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (portalSW w).1 (portalSW w).2
          (withPhases I π ω)))
      (entryVertex D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w)
        (withPhases I π ω)),
      RealizedAccess.exteriorWalk D I o (Closure.sourceType I.plan.g o Q i) Sp v γ) ∧
    (∃ γ : grid.Walk
      (exitVertex D I o (Closure.sourceType I.plan.g o Q i) (sparseSite Sp v w) (withPhases I π ω))
      (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (portalNE w).1
          (withPhases I π ω)).1.1
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (portalNE w).1 (portalNE w).2
          (withPhases I π ω))),
      RealizedAccess.exteriorWalk D I o (Closure.sourceType I.plan.g o Q i) Sp v γ) := by
  have hzv := siteVec_sparseSite Sp v w
  have hz1 : ((siteVec (sparseSite Sp v w)).1 : ℝ) =
      ((v 0 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 0 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hz2 : ((siteVec (sparseSite Sp v w)).2 : ℝ) =
      ((v 1 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w 1 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hSpR : ((Sp : ℕ) : ℝ) = 2 * (100 * ((tR : ℝ) + 1)) := by
    rw [hSp]; push_cast; ring
  obtain ⟨hP0, hP1⟩ := portal_position hPF hp hMoment hμ I hdiv o Sp v π ω hA hW
    (portalSW w).1 (portalSW w).2
  obtain ⟨hN0, hN1⟩ := portal_position hPF hp hMoment hμ I hdiv o Sp v π ω hA hW
    (portalNE w).1 (portalNE w).2
  have hB := corridor_index Sp v tR hSp 1 (portalSW w).2
  have hAi := corridor_index Sp v tR hSp 0 (portalSW w).1
  have hB' := corridor_index Sp v tR hSp 1 (portalNE w).2
  have hAi' := corridor_index Sp v tR hSp 0 (portalNE w).1
  simp only [one_ne_zero, ↓reduceIte] at hB hAi hB' hAi'
  have pw1 : ((portalSW w).1 : ℝ) = (siteCoord w 1 : ℝ) := rfl
  have pw2 : ((portalSW w).2 : ℝ) = (siteCoord w 0 : ℝ) := rfl
  have pn1 : ((portalNE w).1 : ℝ) = (siteCoord w 1 : ℝ) + 1 := by
    simp only [portalNE, portalSW, Prod.fst_add, Int.cast_add, Int.cast_one]
  have pn2 : ((portalNE w).2 : ℝ) = (siteCoord w 0 : ℝ) + 1 := by
    simp only [portalNE, portalSW, Prod.snd_add, Int.cast_add, Int.cast_one]
  rw [pw2] at hB
  rw [pw1] at hAi
  rw [pn2] at hB'
  rw [pn1] at hAi'
  rw [hB] at hP0
  rw [hAi] at hP1
  rw [hB'] at hN0
  rw [hAi'] at hN1
  obtain ⟨hX, hX0, hX1, -⟩ := entry_position D I hdiv hfine o Q i (sparseSite Sp v w) π ω hA hW
  obtain ⟨hY, hY0, hY1, -⟩ := exit_position D I hdiv hfine o Q i (sparseSite Sp v w) π ω hA hW
  have ha := aH_pos I o
  have hb := bH_pos I o
  have hH0 : (0 : ℝ) ≤ (I.plan.H : ℝ) := Nat.cast_nonneg _
  have hKm : armK D I = (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21) := rfl
  have hab : 0 < aH I o + bH I o := by linarith
  have hKab : ((D.margin : ℝ) + 5) * (aH I o + bH I o) + (aH I o + bH I o) / 10 +
      (aH I o + bH I o) / 2000 ≤ armK D I * (aH I o + bH I o) := by
    rw [hKm]
    linarith only [ha, hb, mul_nonneg hH0 ha.le, mul_nonneg hH0 hb.le]
  refine ⟨entry_route D I hfine o _ Sp v w _ _ (100 * ((tR : ℝ) + 1)) (armM D I o Q) hSpR
    ?_ ?_ hX0 hX1 hsp ?_, exit_route D I hfine o _ Sp v w _ _ (100 * ((tR : ℝ) + 1))
    (armM D I o Q) hSpR ?_ ?_ hY0 hY1 hsp ?_⟩
  · rw [abs_le] at hP0 ⊢
    constructor <;> linarith [hP0.1, hP0.2]
  · rw [abs_le] at hP1 ⊢
    constructor <;> linarith [hP1.1, hP1.2]
  · linarith
  · rw [abs_le] at hN0 ⊢
    constructor <;> linarith [hN0.1, hN0.2]
  · rw [abs_le] at hN1 ⊢
    constructor <;> linarith [hN1.1, hN1.2]
  · linarith

/-- **The source spacing**: for every road geometry the corridor spacing exceeds the exterior arm,
the halo radius and the attachment offsets (`Sp` scales with `exteriorGeometryFactor`). -/
theorem hface_spacing_of (I : Run P p S) (o : Fin 2) (D : AccessDesign) (Q : ℕ) (t : Fin D.τ)
    (hbox : (D.type t).box = 4 * Q + 100) (hmargin : D.margin = 100 * (8 * I.plan.H + 21))
    (hwin : D.window = Closure.cutWindow I.plan.H * Closure.exteriorGeometryFactor I.plan.g o) :
    armM D I o Q + (((D.type t).box + D.margin + 2 : ℕ) : ℝ) + 10 ≤
      100 * ((RealizedAccess.testRadius D I.plan.H : ℝ) + 1) := by
  have hle := Finset.le_sup (f := fun t : Fin D.τ => (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  have hT : 100 * D.window + D.margin + (D.type t).box + 10 ≤
      RealizedAccess.testRadius D I.plan.H := by
    unfold RealizedAccess.testRadius RealizedAccess.envelopeRadius
    omega
  have hTR : 100 * (D.window : ℝ) + (D.margin : ℝ) + ((D.type t).box : ℝ) + 10 ≤
      (RealizedAccess.testRadius D I.plan.H : ℝ) := by exact_mod_cast hT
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
    linarith only [hF1, hH0, h1, mul_nonneg hH0 (sub_nonneg.mpr hF1),
      mul_nonneg hH0 (zero_le_one.trans hF1)]
  have hcast : (((D.type t).box + D.margin + 2 : ℕ) : ℝ) =
      ((D.type t).box : ℝ) + (D.margin : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  unfold armM
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ (D.window : ℝ) := Nat.cast_nonneg _
  linarith only [hQ0, hH0, hW0, hTR, hMR, hBR, harm]

/-- **The source spacing**: for every road geometry the corridor spacing exceeds the exterior arm,
the halo radius and the attachment offsets (`Sp` scales with `exteriorGeometryFactor`). -/
theorem hface_spacing_source (I : Run P p S) (o : Fin 2) (m : ℕ)
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ) :
    armM (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
        (10000 * (Closure.candidateRadius I.plan.H m + 1)) +
      ((((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).box +
        (Closure.sourceDesign p I.plan.g o I.plan.H m).margin + 2 : ℕ) : ℝ) + 10 ≤
    100 * ((RealizedAccess.testRadius (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H : ℝ) +
      1) :=
  hface_spacing_of I o _ _ t rfl rfl rfl

/-- **Exterior detours exist** at fixed phases, for every sparse site of the source design,
to the h-face exterior vertices, for every road geometry. -/
theorem exterior_detours_hface (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (m : ℕ)
    (v : Fin 2 → Fin (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
      I.plan.H : ℕ))
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ w : Site,
      (∃ γ : grid.Walk
        (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o
            (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H)
            v).A (portalSW w).1 (withPhases I π ω)).1.1
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o
            (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H)
            v).mA (portalSW w).1 (portalSW w).2 (withPhases I π ω)))
        ((RealizedAccess.road I o
            (shiftLabel ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).incoming
              (sparseSite (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
                I.plan.H) v w)) (withPhases I π ω)).1.1
          (RealizedAccess.exterior (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
            ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t)
            (sparseSite (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
              I.plan.H) v w) false (withPhases I π ω))),
        RealizedAccess.exteriorWalk (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
          ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t)
          (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H) v γ) ∧
      (∃ γ : grid.Walk
        ((RealizedAccess.road I o
            (shiftLabel ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).outgoing
              (sparseSite (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
                I.plan.H) v w)) (withPhases I π ω)).1.1
          (RealizedAccess.exterior (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
            ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t)
            (sparseSite (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
              I.plan.H) v w) true (withPhases I π ω)))
        (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o
            (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H)
            v).A (portalNE w).1 (withPhases I π ω)).1.1
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o
            (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H)
            v).mA (portalNE w).1 (portalNE w).2 (withPhases I π ω))),
        RealizedAccess.exteriorWalk (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
          ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t)
          (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H)
          v γ) := by
  filter_upwards [ae_tracked I hPF hdiv o π] with ω hω w
  exact hface_detours_of hPF hp hMoment hμ I hdiv hfine o _ _ _ _ v
    (RealizedAccess.testRadius (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H) rfl
    (hface_spacing_source I o m t) π ω hω.1 hω.2 w

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
