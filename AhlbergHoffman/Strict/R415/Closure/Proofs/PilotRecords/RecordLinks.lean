/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
import Mathlib.Tactic

/-! # The link lists and charged savings of the source record

A retained piece of the source record carries one link per wall crossed between its two cuts,
`col (i + 1) - col i` of them on a clean piece and none otherwise. Consecutive cuts are within
`2 K` of each other in frame coordinates, so their columns differ by at most `⌈2 K⌉₊ + 1`, which is
at most `q` by the source geometry (`OrderedNumeric`). The charged tunnel
savings and cut errors of the record are the nonnegative maxima and sums `savingAt`, `errorAt`
(or `0` on the halo).
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The source-geometry facts used for the link lists: `0 < K`, `H < K / 10` and
`⌈2 K⌉₊ + 1 ≤ q`. -/
theorem sourceGeometry_link_facts {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm} {p : ℝ}
    {f : FlatFace μ} {b : Plan f} {o : Fin 2} {θ : Access.ThinShape} {ch : ExtractionChoices}
    (hg : sourceGeometry (P := P) (F := F) (p := p) b o θ ch) :
    0 < ch.K ∧ ch.H < ch.K / 10 ∧ ⌈2 * ch.K⌉₊ + 1 ≤ b.q := by
  obtain ⟨-, -, -, -, -, c6, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, c42, -, -, -, -, c47, -⟩ := hg
  exact ⟨c6, c42, c47⟩

/-- **Every piece of a skeleton record built on a cut chain carries at most `⌈2 K⌉₊ + 1`
links.** -/
theorem skeleton_linkList_length_le {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ}
    {γ : grid.Walk 0 z} {K H : ℝ} {N : ℕ}
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hHK : H ≤ K) (raw : ℕ → ℝ) (bad marked : Finset ℕ) (row : ℕ → ℤ) (G : Finset ℕ)
    {i : ℕ} (hi : i < N - 1) :
    (PieceSkeleton.linkList ⟨N - 1, raw, bad, marked, cutColumn p, row⟩ G i).length ≤
      ⌈2 * K⌉₊ + 1 := by
  rw [PieceSkeleton.linkList_length]
  split_ifs
  · have hd := dist_cutVisit_succ_le p hHK (h := i) (by omega)
    have h := int_abs_le_ceil (abs_column_sub_le hd)
    have h' : |cutColumn p (i + 1) - cutColumn p i| ≤ (⌈2 * K⌉₊ : ℤ) + 1 := h
    rw [abs_le] at h'
    change (cutColumn p (i + 1) - cutColumn p i).toNat ≤ ⌈2 * K⌉₊ + 1
    omega
  · exact Nat.zero_le _

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **Every piece of the source record carries at most `q` links.** -/
theorem phasedRecord_links_length
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K (fineAt hPF hp hMoment hμ I o).H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω) :
    ∀ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
      ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).links i).length ≤ I.plan.q := by
  obtain ⟨hK, hH10, hq⟩ := sourceGeometry_link_facts
    (Proofs.PilotRecords.sourceGeometry_run hPF hp hMoment hμ hnum I o)
  have hHK : (fineAt hPF hp hMoment hμ I o).H ≤ (fineAt hPF hp hMoment hμ I o).K := by linarith
  intro i
  exact (skeleton_linkList_length_le cuts hHK _ _ _ _ _ i.isLt).trans hq

/-- **The charged tunnel savings of the source record are nonnegative.** -/
theorem phasedRecord_tunnel_nonneg (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω) :
    ∀ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
      (0 : ℝ) ≤ (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).tunnel i := by
  intro i
  simp only [phasedRecordAt, PieceSkeleton.toRecord]
  split_ifs
  · exact le_rfl
  · exact NNReal.coe_nonneg _

/-- **The cut errors of the source record are nonnegative.** -/
theorem phasedRecord_cutError_nonneg (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω) :
    ∀ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
      (0 : ℝ) ≤ (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cutError i := by
  intro i
  simp only [phasedRecordAt, PieceSkeleton.toRecord]
  split_ifs
  · exact le_rfl
  · exact NNReal.coe_nonneg _

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
