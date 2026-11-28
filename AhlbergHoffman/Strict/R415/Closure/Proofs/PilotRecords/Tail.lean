/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
import Mathlib.Tactic

/-! # The tail charges of the source record

The record's tunnel savings and cut errors vanish on the halo. Off the halo they are the maximum
of the access rewards over the test types at the piece's site (`savingAt`) and the access error at
that site (`errorAt`). The maximum is attained at some type, since the design has at least one test
type. So the record's tail charges are the selected loss of the chronological list of retained
sites with these types. That list is a thin sequence, so its loss is at most the access
tail functional of the template's orientation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The source design has at least one test type. -/
theorem designAt_tau_pos (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :
    0 < (designAt hPF hp hMoment hμ I o).τ := by
  simp only [designAt, sourceDesign]
  exact Fintype.card_pos

/-- **The tail charges of the source record are dominated by the access tail of its template**,
once its retained sites form a thin sequence. -/
theorem phasedRecord_tail_le (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω)
    (a : Fin (I.plan.links : ℕ)) (ha : Links.templateOrientation I a = o)
    (hthin : P4.IsThinSequence (shapeAt hPF hp hMoment hμ I o).E (shapeAt hPF hp hMoment hμ I o).H
      (shapeAt hPF hp hMoment hμ I o).c (shapeAt hPF hp hMoment hμ I o).m₀ I.N
      (shapeAt hPF hp hMoment hμ I o).δ (retainedSitesAt hPF hp hMoment hμ I o γ cuts ω)) :
    ENNReal.ofReal (∑ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
        (P7.tailCharge I.plan.T ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).tunnel i) +
          P7.tailCharge I.plan.T ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cutError i))) ≤
      (fieldsAt hPF hp hMoment hμ I).tail a ω := by
  have htail : (fieldsAt hPF hp hMoment hμ I).tail a ω =
      Access.selectedTail (shapeAt hPF hp hMoment hμ I o) I.N I.plan.T
        (RealizedAccess.reward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o)
        (RealizedAccess.error hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o) ω := by
    subst ha
    rfl
  rw [htail]
  have : Nonempty (Fin (designAt hPF hp hMoment hμ I o).τ) :=
    ⟨⟨0, designAt_tau_pos hPF hp hMoment hμ I o⟩⟩
  have hex : ∀ i : ℕ, ∃ j : Fin (designAt hPF hp hMoment hμ I o).τ,
      savingAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω =
        RealizedAccess.reward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i))))) j
          ω := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => RealizedAccess.reward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i))))) j ω)
    exact ⟨j, hj⟩
  choose typ htyp using hex
  have h0 : P7.tailCharge I.plan.T 0 = 0 := by
    unfold P7.tailCharge
    split_ifs <;> rfl
  have hsum : (∑ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
        (P7.tailCharge I.plan.T ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).tunnel i) +
          P7.tailCharge I.plan.T ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cutError i))) =
      ∑ i ∈ range (N - 1) \ Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
          IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ (cutVisit cuts i)
            (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh,
        (P7.tailCharge I.plan.T (RealizedAccess.reward hPF hp hMoment hμ
            (designAt hPF hp hMoment hμ I o) I o
            (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))))
            (typ i) ω : ℝ) +
          P7.tailCharge I.plan.T (RealizedAccess.error hPF hp hMoment hμ
            (designAt hPF hp hMoment hμ I o) I o
            (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))))
            ω : ℝ)) := by
    rw [← PieceSkeleton.sum_fin_ite]
    show (∑ i : Fin (N - 1), (P7.tailCharge I.plan.T
        (if i.val ∈ Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
            IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ (cutVisit cuts i)
              (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh then 0
          else (savingAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω : ℝ)) +
      P7.tailCharge I.plan.T
        (if i.val ∈ Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
            IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ (cutVisit cuts i)
              (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh then 0
          else (errorAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω : ℝ)))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [h0, add_zero]
    · rw [htyp i]
      rfl
  rw [hsum]
  have hl : Access.IsSelectedList (shapeAt hPF hp hMoment hμ I o) I.N
      (((range (N - 1) \ Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
          IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ (cutVisit cuts i)
            (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh).sort (· ≤ ·)).map
        fun i => (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))),
          typ i)) := by
    unfold Access.IsSelectedList
    rw [List.map_map]
    exact hthin
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (Access.le_selectedTail hl ω)
  unfold Access.selectedLoss
  rw [List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
