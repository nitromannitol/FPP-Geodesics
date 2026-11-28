/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.AnnularSource
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.SelectedVisit
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Marked
import Mathlib.Tactic

/-! # The cuts of an unmarked piece lie on their walls

* An unmarked piece has no bad fine interval meeting the two mark intervals around it
  (`good_of_not_marked`). Both terminal arcs of its cuts lie there, so both terminal fine
  tests succeed (`terminalGood_of_window`).
* When the terminal test succeeds, every candidate's label is a wall. The selected visit is an
  occurrence of a wall `l`, which lies within `s/500` of the source level `x₀ = l.index`
  (`wall_coord_near`). So `l.index` is the rounded first coordinate of the visit, i.e. the cut's
  column (`selectedVisit_on_wall`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Every occurrence of a wall lies within `s/500` of its source level. -/
theorem wall_coord_near (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l : RoadLabel) (hl : l.family = 1)
    (u : ℤ) :
    |sourceFrame I o ((1 / (I.n : ℝ)) • toPlane ((RealizedAccess.road I o l ω).1.1 u)) 0 -
      l.index| ≤ (I.plan.g.s : ℝ) / 500 := by
  have hdir := sourceFrame_outputDirection I o
  have htr := source_tracking I o hT l u
  have hY := meshPoint_world_source I o
    (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))
  have hc := (norm_le_pi_norm _ 0).trans htr
  have hidx := PilotCorridors.meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o)
    l hl ω
  rw [hY] at hidx
  dsimp only at hidx
  have hf : ¬ l.family = 0 := by rw [hl]; decide
  simp only [hf, ↓reduceIte, hdir.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, Pi.single_apply, zero_ne_one, mul_zero, sub_zero] at hc
  rw [hidx] at hc
  exact hc

/-- **A good terminal test puts the selected visit on the wall of its column.** -/
theorem selectedVisit_on_wall (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (m : ℕ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ)
    (hgood : terminalGood I o γ ch fp a b)
    (hne : (cutCandidates I o m γ ch fp a b ω).Nonempty) :
    ∃ u : ℤ, γ.getVert (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω) =
      (Links.wall I (RealizedAccess.world o)
        ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
          (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω : ℝ) 0 + 1 / 2⌋ ω).1.1 u := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have hmem := selectedVisit_mem hPF hp hMoment hμ I o m γ ch fp a b ω hne
  simp only [cutCandidates, Finset.mem_filter, Finset.mem_range] at hmem
  obtain ⟨-, -, -, -, l, -, hfam, u, hu, -⟩ := hmem
  have hf1 : l.family = 1 := hfam hgood
  have hnear := wall_coord_near I o hT hdiv l hf1 u
  rw [hu] at hnear
  have hcol : ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
      (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω : ℝ) 0 + 1 / 2⌋ = l.index := by
    rw [Geometry.walkCoordinates_natCast]
    have h' := abs_le.mp hnear
    rw [Int.floor_eq_iff]
    constructor <;> linarith [h'.1, h'.2]
  refine ⟨u, ?_⟩
  rw [hcol, ← hu]
  have hroad : RealizedAccess.road I o l ω = Links.wall I (RealizedAccess.world o) l.index ω := by
    simp only [RealizedAccess.road, PilotAccess.copy_of_family_eq I o l hf1, Links.wall]
  rw [hroad]

/-- A terminal test succeeds when no bad fine interval meets a window containing its arc. -/
theorem terminalGood_of_window (I : Run P p S) (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) {a b A B : ℝ}
    (hwin : ∀ j : Fin M, fp.time j.castSucc ≤ B → A ≤ fp.time j.succ →
      (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∈ ch.Uf)
    (hA : A ≤ terminalStart I o γ ch.H a b) (hB : b ≤ B) :
    terminalGood I o γ ch fp a b :=
  fun j h1 h2 => hwin j (h1.trans hB) (hA.trans h2)

/-- An unmarked piece has no bad fine interval meeting the two mark intervals around it. -/
theorem good_of_not_marked {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ}
    {γ : grid.Walk 0 z} {K H ϱ : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)
    (μ' : PlaneNorm) (U : Set Plane) (s σ bb : ℝ) {i : ℕ} (hi : i ∈ Finset.range (N - 1))
    (hnm : i ∉ markedSet cuts fp μ' U s σ bb) :
    ∀ j : Fin Mf, fp.time j.castSucc ≤ markTime cuts (i + 2) → markTime cuts i ≤ fp.time j.succ →
      (μ'.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∈ U := by
  intro j h1 h2
  by_contra hbad
  apply hnm
  simp only [markedSet, Finset.mem_filter]
  exact ⟨hi, Or.inr ⟨j, hbad, h1, h2⟩⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
