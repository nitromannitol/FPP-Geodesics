/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.ExteriorWindows
public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.PrimaryGeometry
import Mathlib.Tactic

/-! # Access roads in the source frame, and actual cut candidates

The access world of orientation `o` starts at `0`, so its mesh point is the source frame of the
scaled position (`meshPoint_world_source`). The source frame sends the two road directions to
the unit coordinate vectors, so, on the tracking clause of the regular event (`RoadsTracked`),
every vertex occurrence of a realized access road is within `s/500` of its displacement plus the
clock times its unit direction (`source_tracking`). Since a comparison road's displacement has
transverse coordinate equal to its index, and a wall's has longitudinal coordinate equal to its
index (`PilotCorridors.meshPoint_comparison`, `PilotCorridors.meshPoint_wall`), every vertex
`γ_k` of the walk that is an occurrence of a realized access road, at a time `k` of the
terminal arc, is an actual cut candidate: its label is within `1 ≤ 4` of the vertex's cell and
its clock within `1/2 + s/500 ≤ 2` of the cell's center level (`mem_cutCandidates_of_meet`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The tracking clause of the regular event, in the access world of orientation `o`. -/
def RoadsTracked (I : Run P p S) (o : Fin 2) (ω : I.Ω) : Prop :=
  ∀ (l : RoadLabel) (u : ℝ),
    ‖I.plan.g.frame ((1/(I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o l ω) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω)) -
      (RealizedAccess.road I o l ω).1.2 u • Recipes.Output.outputDirection I.plan.g
        (if l.family = 0 then o else Gauges.transverse o))‖ ≤ (I.plan.g.s : ℝ)/1000

theorem meshPoint_world_source (I : Run P p S) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (RealizedAccess.world o) x =
      (sourceFrame I o ((1 / (I.n : ℝ)) • x) 0, sourceFrame I o ((1 / (I.n : ℝ)) • x) 1) := by
  rw [RealizedAccess.world, Recipes.Integrator.LinkCoding.MomentEstimates.meshPoint_zero_origin, sourceFrame,
    Recipes.Integrator.PieceLinks.primaryFrame_apply]
  simp

theorem sourceFrame_outputDirection (I : Run P p S) (o : Fin 2) :
    sourceFrame I o (Recipes.Output.outputDirection I.plan.g o) = Pi.single 0 1 ∧
    sourceFrame I o (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) =
      Pi.single 1 1 :=
  Recipes.Integrator.PieceLinks.primaryFrame_direction I o

/-- **Tracking in the source frame**: a vertex occurrence of a realized access road is within
`s/500` of its displacement plus the clock times its unit direction. -/
theorem source_tracking (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (l : RoadLabel) (u : ℤ) :
    ‖sourceFrame I o ((1 / (I.n : ℝ)) • toPlane ((RealizedAccess.road I o l ω).1.1 u)) -
        sourceFrame I o ((1 / (I.n : ℝ)) •
          toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω)) -
        (RealizedAccess.road I o l ω).1.2 u • sourceFrame I o (Recipes.Output.outputDirection
          I.plan.g (if l.family = 0 then o else Gauges.transverse o))‖ ≤
      (I.plan.g.s : ℝ) / 500 := by
  have h := hT l u
  rw [P1.walkPoint_int] at h
  set w := (1 / (I.n : ℝ)) • (toPlane ((RealizedAccess.road I o l ω).1.1 u) -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω)) -
    (RealizedAccess.road I o l ω).1.2 u • Recipes.Output.outputDirection I.plan.g
      (if l.family = 0 then o else Gauges.transverse o) with hw
  have h2 := Recipes.Integrator.PieceLinks.primaryFrame_norm I o w
  have he : sourceFrame I o w =
      sourceFrame I o ((1 / (I.n : ℝ)) • toPlane ((RealizedAccess.road I o l ω).1.1 u)) -
        sourceFrame I o ((1 / (I.n : ℝ)) •
          toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω)) -
        (RealizedAccess.road I o l ω).1.2 u • sourceFrame I o (Recipes.Output.outputDirection
          I.plan.g (if l.family = 0 then o else Gauges.transverse o)) := by
    rw [hw]
    simp only [map_sub, smul_sub, map_smul]
  rw [← he]
  change ‖Recipes.Integrator.PieceLinks.primaryFrame I o w‖ ≤ _
  linarith

/-- The label of an occurrence is near the cell of the vertex: within one index. -/
theorem index_near_floor {X idx : ℝ} {i : ℤ} (hi : (i : ℝ) = idx) (h : |X - idx| ≤ 1 / 2) :
    |i - ⌊X⌋| ≤ 4 := by
  have h1 := Int.floor_le X
  have h2 := Int.lt_floor_add_one X
  have hb := abs_le.mp h
  have hu : ((i - ⌊X⌋ : ℤ) : ℝ) < 5 := by push_cast; linarith
  have hl : (-5 : ℝ) < ((i - ⌊X⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hu' : i - ⌊X⌋ < 5 := by exact_mod_cast hu
  have hl' : -5 < i - ⌊X⌋ := by exact_mod_cast hl
  rw [abs_le]
  constructor <;> omega

theorem clock_near_floor {X Y τ : ℝ} (h : |X - Y - τ| ≤ 1 / 2) :
    |τ - ((⌊X⌋ : ℝ) + 1 / 2 - Y)| ≤ 2 := by
  have h1 := Int.floor_le X
  have h2 := Int.lt_floor_add_one X
  have hb := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith

theorem mem_nearLabels_of {c : ℤ × ℤ} {l : RoadLabel}
    (h : |l.index - (if l.family = 0 then c.2 else c.1)| ≤ 4) : l ∈ nearLabels 4 c := by
  obtain ⟨f, i⟩ := l
  refine Finset.mem_image.mpr ⟨(f, i - (if f = 0 then c.2 else c.1)), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    have := abs_le.mp h
    exact ⟨by push_cast at this ⊢; linarith [this.1], by push_cast at this ⊢; linarith [this.2]⟩
  · simp only [RoadLabel.mk.injEq, true_and]
    ring

/-- The cell of a lattice point in the source frame of orientation `o`. -/
def sourceCell (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ) : ℤ × ℤ :=
  (⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane x) 0⌋,
    ⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane x) 1⌋)

/-- Every vertex occurrence of a realized access road has its label near its cell and its
clock near the cell's center level. -/
theorem occurrence_near (I : Run P p S) (o : Fin 2) {ω : I.Ω}
    (hT : RoadsTracked I o ω) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (l : RoadLabel) (u : ℤ) :
    l ∈ nearLabels 4 (sourceCell I o ((RealizedAccess.road I o l ω).1.1 u)) ∧
      |(RealizedAccess.road I o l ω).1.2 u - RealizedAccess.centerLevel I o l
        (sourceCell I o ((RealizedAccess.road I o l ω).1.1 u)) ω| ≤ 2 := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have htr := source_tracking I o hT l u
  have hY := meshPoint_world_source I o
    (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))
  have hdir := sourceFrame_outputDirection I o
  have hc0 := (norm_le_pi_norm _ 0).trans htr
  have hc1 := (norm_le_pi_norm _ 1).trans htr
  unfold sourceCell
  constructor
  · apply mem_nearLabels_of
    by_cases hf : l.family = 0
    · have hidx := PilotCorridors.meshPoint_comparison I o l hf ω
      rw [hY] at hidx
      dsimp only at hidx
      simp only [hf, ↓reduceIte, hdir.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, Pi.single_apply, one_ne_zero, mul_zero, sub_zero] at hc1 ⊢
      rw [hidx] at hc1
      exact index_near_floor rfl (by linarith)
    · have hf1 : l.family = 1 := by omega
      have hidx := PilotCorridors.meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o)
        l hf1 ω
      rw [hY] at hidx
      dsimp only at hidx
      simp only [hf, ↓reduceIte, hdir.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, Pi.single_apply, zero_ne_one, mul_zero, sub_zero] at hc0 ⊢
      rw [hidx] at hc0
      exact index_near_floor rfl (by linarith)
  · simp only [RealizedAccess.centerLevel]
    rw [hY]
    dsimp only
    by_cases hf : l.family = 0
    · simp only [hf, ↓reduceIte, hdir.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, Pi.single_apply, mul_one] at hc0 ⊢
      exact clock_near_floor (by linarith)
    · simp only [hf, ↓reduceIte, hdir.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, Pi.single_apply, mul_one] at hc1 ⊢
      exact clock_near_floor (by linarith)

/-- **A meeting with a realized access road on the terminal arc is an actual cut candidate.** -/
theorem mem_cutCandidates_of_meet (I : Run P p S) (o : Fin 2) {ω : I.Ω}
    (hT : RoadsTracked I o ω) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (m : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M)
    (a b : ℝ) (l : RoadLabel) (k : ℕ) (hk : k ≤ γ.length) (ha : a < k) (hb : (k : ℝ) ≤ b)
    (hts : terminalStart I o γ ch.H a b ≤ k)
    (hfam : terminalGood I o γ ch fp a b → l.family = 1)
    (u : ℤ) (hu : (RealizedAccess.road I o l ω).1.1 u = γ.getVert k) :
    k ∈ cutCandidates I o m γ ch fp a b ω := by
  have h := occurrence_near I o hT hdiv l u
  rw [hu] at h
  simp only [cutCandidates, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, ha, hb, hts, l, h.1, hfam, u, hu, h.2⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
