/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
import Mathlib.Tactic

/-! # The selected visit is an actual candidate

When the actual candidate set is nonempty, the single objective has a minimizer on it (a finite
set), so the chronological first minimizer `selectedVisit` is a candidate
(`selectedVisit_mem`). The candidate filter places it in `(a, b]` after the terminal start
(`selectedVisit_bounds`) and makes its objective at most every candidate's
(`selectedVisit_min`). Hence, if a separated tuple at the mark consists of candidate cells, the
selected objective is at most the tuple's minimal objective, so at most the mark error
(`objective_selectedVisit_le_markError`). After the terminal start the walk stays in the closed
`H`-ball around the mark: a later point outside it would give, by intermediate values, a later
time at distance exactly `H` (`dist_le_of_terminalStart_le`).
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

theorem selectedVisit_mem (I : Run P p S) (o : Fin 2) (m : ℕ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) (ω : I.Ω)
    (hne : (cutCandidates I o m γ ch fp a b ω).Nonempty) :
    selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω ∈ cutCandidates I o m γ ch fp a b ω := by
  simp only [selectedVisit]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exfalso
    apply h
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun k =>
      RealizedAccess.objective hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        (⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) 0⌋,
          ⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) 1⌋) ω) hne
    exact ⟨k, hk, hmin⟩

theorem selectedVisit_bounds (I : Run P p S) (o : Fin 2) (m : ℕ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) (ω : I.Ω)
    (hne : (cutCandidates I o m γ ch fp a b ω).Nonempty) :
    a < selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω ∧
      (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω : ℝ) ≤ b ∧
      terminalStart I o γ ch.H a b ≤ selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω := by
  have h := selectedVisit_mem hPF hp hMoment hμ I o m γ ch fp a b ω hne
  simp only [cutCandidates, Finset.mem_filter] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem selectedVisit_min (I : Run P p S) (o : Fin 2) (m : ℕ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) (ω : I.Ω)
    (hne : (cutCandidates I o m γ ch fp a b ω).Nonempty) :
    ∀ k ∈ cutCandidates I o m γ ch fp a b ω,
      RealizedAccess.objective hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
          (⌊sourceFrame I o ((1 / (I.n : ℝ)) •
              toPlane (γ.getVert (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω))) 0⌋,
            ⌊sourceFrame I o ((1 / (I.n : ℝ)) •
              toPlane (γ.getVert (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω))) 1⌋) ω ≤
        RealizedAccess.objective hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
          (⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) 0⌋,
            ⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) 1⌋) ω := by
  simp only [selectedVisit]
  split_ifs with h
  · exact (Nat.find_spec h).2
  · exfalso
    apply h
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun k =>
      RealizedAccess.objective hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        (⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) 0⌋,
          ⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) 1⌋) ω) hne
    exact ⟨k, hk, hmin⟩

/-- **Joint control of the selected cut**: if a separated tuple at the mark consists of actual
candidate cells, the selected objective is at most the mark error. -/
theorem objective_selectedVisit_le_markError (I : Run P p S) (o : Fin 2) (m : ℕ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) (ω : I.Ω) (c₀ : ℤ × ℤ)
    (hT : ∃ J ∈ separatedTuples (sourceDesign p I.plan.g o I.plan.H m),
      ∀ j : Fin ((sourceDesign p I.plan.g o I.plan.H m).candidates : ℕ),
        ∃ k ∈ cutCandidates I o m γ ch fp a b ω,
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 1⌋) =
          c₀ + markOffset (sourceDesign p I.plan.g o I.plan.H m).markRadius (J j)) :
    RealizedAccess.objective hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
            (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω : ℝ) 0⌋,
          ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
            (selectedVisit hPF hp hMoment hμ I o m γ ch fp a b ω : ℝ) 1⌋) ω ≤
      RealizedAccess.markError hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        c₀ ω := by
  obtain ⟨J, hJ, hall⟩ := hT
  have hne : (cutCandidates I o m γ ch fp a b ω).Nonempty := by
    obtain ⟨k, hk, -⟩ := hall ⟨0, PNat.pos _⟩
    exact ⟨k, hk⟩
  have hmin := selectedVisit_min hPF hp hMoment hμ I o m γ ch fp a b ω hne
  rw [Geometry.walkCoordinates_natCast]
  unfold RealizedAccess.markError cutEnvelope
  refine le_trans ?_ (P4.candidateMinimum_le_maximum _ _ _ hJ ω)
  unfold P4.candidateMinimum
  refine Finset.le_inf' _ _ (fun j _ => ?_)
  obtain ⟨k, hk, hcell⟩ := hall j
  rw [Geometry.walkCoordinates_natCast] at hcell
  beta_reduce
  rw [← hcell]
  exact hmin k hk

/-- After the terminal start, the walk stays in the closed `H`-ball around the mark. -/
theorem dist_le_of_terminalStart_le (I : Run P p S) (o : Fin 2) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) {H a b u : ℝ} (hH : 0 ≤ H) (hau : a ≤ u) (hub : u ≤ b)
    (hu : terminalStart I o γ H a b ≤ u) :
    dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ u)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) ≤ H := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hcont : Continuous fun t => dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) :=
    (Geometry.walkCoordinates_lipschitz (sourceFrame I o) hn γ).continuous.dist continuous_const
  by_contra hc
  push Not at hc
  have hsub := intermediate_value_Icc' hub hcont.continuousOn
  have hmem : H ∈ Icc (dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ b)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b))
      (dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ u)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ b)) := by
    rw [dist_self]
    exact ⟨hH, hc.le⟩
  obtain ⟨t', ht', hteq⟩ := hsub hmem
  have hbdd : BddAbove {t | t ∈ Icc a b ∧
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) = H} := ⟨b, fun t ht => ht.1.2⟩
  have hle : t' ≤ terminalStart I o γ H a b :=
    le_csSup hbdd ⟨⟨hau.trans ht'.1, ht'.2⟩, hteq⟩
  have htu : t' = u := le_antisymm (hle.trans hu) ht'.1
  rw [htu] at hteq
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
