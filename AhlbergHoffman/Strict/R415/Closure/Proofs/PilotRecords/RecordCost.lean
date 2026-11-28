/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
import Mathlib.Tactic

/-! # The costs of the source record

The source record is the skeleton record `PieceSkeleton.toRecord` on the clean pieces of its own
halo, with the phased row data at the cuts as the requested gauges and the reference data as the
reference gauges. On a clean piece the shared gauge is the requested gauge of its own row at both
ends, since rows are constant across consecutive unmarked pieces. So the unclipped comparison of a
clean piece is the per-piece link bound. Off the halo every piece is good, and
the shared gauges at its ends are row or reference data. So the charged tunnel bound is the
per-piece tunnel bound; on the halo both sides vanish.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

section Skeleton

variable (K : PieceSkeleton) (J : ℕ) (R : Finset ℕ) (β : ℝ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ)
  (Y E : ℕ → ℝ)

/-- **The unclipped comparison of a skeleton record**: on a clean piece the links of its walls
cost at most the piece's normalized cost, given the per-piece link bound on unmarked pieces and
constant rows across consecutive unmarked pieces. -/
theorem toRecord_unclipped
    (hadj : ∀ i, i + 1 < K.m → i ∉ K.marked → i + 1 ∉ K.marked → K.row i = K.row (i + 1))
    (x : ℕ → ℤ → ℝ)
    (hlink : ∀ i ∈ range K.m, i ∉ K.marked → 0 ≤ K.col i →
      (∑ ν ∈ range (K.col (i + 1) - K.col i).toNat, x (K.col i + ν).toNat (K.row i)) ≤
        (K.raw i - ghat (i + 1) (K.row i) + ghat i (K.row i)) / β) :
    ∀ i ∈ (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).regular,
      (((K.toRecord J R (K.cleanSet J R) β ghat gref Y E).links i).map
        fun l => x l.1 l.2).sum ≤ (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).cost i := by
  intro i hi
  have hiG : (i : ℕ) ∈ K.cleanSet J R := (mem_filter.1 hi).2
  have hm := K.mem_cleanSet hiG
  have h0 := hm.2.nonneg
  change ((K.linkList (K.cleanSet J R) i).map fun l => x l.1 l.2).sum ≤
    (if (i : ℕ) ∈ R then 0 else (K.raw i - K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) +
      K.gaugeAt (K.cleanSet J R) ghat gref i) / β)
  have hs : K.gaugeAt (K.cleanSet J R) ghat gref i = ghat i (K.row i) := by
    unfold PieceSkeleton.gaugeAt
    refine Geometry.sharedDatum_start _ _ _ (fun j hj hj1 => ?_) hiG
    have hj' := K.mem_cleanSet hj
    have hj1' := K.mem_cleanSet hj1
    rw [hadj j (mem_range.1 hj1'.1.1) hj'.1.2.1 hj1'.1.2.1]
  have he : K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) = ghat (i + 1) (K.row i) :=
    K.gaugeAt_clean_end ghat gref hiG
  simp only [hm.1.2.2, ↓reduceIte, hs, he]
  unfold PieceSkeleton.linkList
  simp only [hiG, ↓reduceIte, List.map_map]
  have hcast : ((List.range (K.col (i + 1) - K.col i).toNat).map
      ((fun l : ℕ × ℤ => x l.1 l.2) ∘ fun ν : ℕ => ((K.col i + (ν : ℤ)).toNat, K.row i))) =
      (List.range (K.col (i + 1) - K.col i).toNat).map
        fun ν : ℕ => x (K.col i + ν).toNat (K.row i) := rfl
  have hsum : ((List.range (K.col (i + 1) - K.col i).toNat).map
      fun ν : ℕ => ((fun j => x (K.col i + j).toNat (K.row i)) ν)).sum =
      ∑ ν ∈ range (K.col (i + 1) - K.col i).toNat, x (K.col i + ν).toNat (K.row i) :=
    list_range_sum _ (fun ν => x (K.col i + ν).toNat (K.row i))
  rw [hcast, hsum]
  exact hlink i hm.1.1 hm.1.2.1 h0

/-- **The charged tunnel bound of a skeleton record**: every piece outside the halo is good, and
the shared gauges at its ends are requested or reference gauges; on the halo both sides vanish. -/
theorem toRecord_tunnel (hBR : K.bad ⊆ R)
    (htun : ∀ i ∈ range K.m, i ∉ K.bad → ∀ g g' : ℝ,
      ((∃ r, g = ghat i r) ∨ g = gref i) → ((∃ r, g' = ghat (i + 1) r) ∨ g' = gref (i + 1)) →
      -(Y i + E i) ≤ (K.raw i - g' + g) / β) :
    ∀ i, -((K.toRecord J R (K.cleanSet J R) β ghat gref Y E).tunnel i +
      (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).cutError i) ≤
        (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).cost i := by
  intro i
  change -((if (i : ℕ) ∈ R then 0 else Y i) + (if (i : ℕ) ∈ R then 0 else E i)) ≤
    (if (i : ℕ) ∈ R then 0 else (K.raw i - K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) +
      K.gaugeAt (K.cleanSet J R) ghat gref i) / β)
  by_cases hiR : (i : ℕ) ∈ R
  · simp [hiR]
  · simp only [hiR, ↓reduceIte]
    have hallow := K.gaugeAt_mem (K.cleanSet J R) ghat gref
      (fun h => {y | (∃ r, y = ghat h r) ∨ y = gref h})
      (fun h r => Or.inl ⟨r, rfl⟩) (fun h => Or.inr rfl)
    exact htun i (mem_range.2 i.isLt) (fun hb => hiR (hBR hb)) _ _ (hallow i) (hallow (i + 1))

end Skeleton

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **The unclipped comparison of the source record**, from the per-piece link bound on
unmarked pieces. -/
theorem phasedRecord_unclipped (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω)
    (a : Fin (I.plan.links : ℕ)) (ha : Links.templateOrientation I a = o)
    (hlink : ∀ i ∈ range (N - 1),
      i ∉ markedSet cuts fp μ (fineAt hPF hp hMoment hμ I o).Uf (I.plan.g.s : ℝ)
        (1 / (I.plan.phaseSize : ℝ)) (fineAt hPF hp hMoment hμ I o).bb →
      (∑ ν ∈ range (cutColumn cuts (i + 1) - cutColumn cuts i).toNat,
        Closure.Improvement.phasedRowValue hPF hp hMoment hμ I (RealizedAccess.world o)
          (cutColumn cuts i + (ν : ℤ)) (pieceRows cuts fp (I.plan.g.s : ℝ)
            (1 / (I.plan.phaseSize : ℝ)) (fineAt hPF hp hMoment hμ I o).bb i) ω / I.β) ≤
        (rawCost (RealizedAccess.environment I o ω) I.f.h γ (cutVisit cuts i)
            (cutVisit cuts (i + 1)) -
          phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts (i + 1)))
            (pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
              (fineAt hPF hp hMoment hμ I o).bb i) ω +
          phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i))
            (pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
              (fineAt hPF hp hMoment hμ I o).bb i) ω) / I.β) :
    ∀ i ∈ (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).regular,
      (((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).links i).map fun l =>
        Closure.Improvement.phasedRecipeRows hPF hp hMoment hμ I a l.1 l.2 ω).sum ≤
        (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cost i := by
  unfold phasedRecordAt
  dsimp only
  refine toRecord_unclipped _ _ _ _ _ _ _ _ ?_
    (fun j k => Closure.Improvement.phasedRecipeRows hPF hp hMoment hμ I a j k ω) ?_
  · intro i hi hm _
    have hi' : i < N - 1 := by
      have : i + 1 < N - 1 := hi
      omega
    exact pieceRows_succ_eq cuts fp hi' (fun h => hm (mem_inter.2 ⟨h, mem_range.2 hi'⟩))
  · intro i hi hm h0
    have hi' : i < N - 1 := mem_range.1 hi
    have h := hlink i hi (fun h => hm (mem_inter.2 ⟨h, mem_range.2 hi'⟩))
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hc : (0 : ℤ) ≤ cutColumn cuts i + (ν : ℤ) := by
      have : (0 : ℤ) ≤ cutColumn cuts i := h0
      omega
    unfold Closure.Improvement.phasedRecipeRows
    rw [ha]
    show Closure.Improvement.phasedRowValue hPF hp hMoment hμ I (RealizedAccess.world o)
        (((cutColumn cuts i + (ν : ℤ)).toNat : ℕ) : ℤ) (pieceRows cuts fp (I.plan.g.s : ℝ)
          (1 / (I.plan.phaseSize : ℝ)) (fineAt hPF hp hMoment hμ I o).bb i) ω / I.β = _
    rw [Int.toNat_of_nonneg hc]

/-- The halo of the source record contains its bad pieces (`θh < 1`, source geometry clause
48). -/
theorem bad_subset_halo {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm} {p : ℝ}
    {f : FlatFace μ} {b : Plan f} {o : Fin 2} {θ : Access.ThinShape} {ch : ExtractionChoices}
    (hg : sourceGeometry (P := P) (F := F) (p := p) b o θ ch) (m : ℕ) (B : Finset ℕ)
    (hB : B ⊆ range m) : B ⊆ Geometry.densityHalo m B ch.θh := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c48, -⟩ := hg
  exact Geometry.bad_subset_densityHalo m B hB c48

/-- **The charged tunnel bound of the source record**, from the per-piece tunnel bound on
good pieces. -/
theorem phasedRecord_tunnel
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω)
    (htun : ∀ i ∈ range (N - 1),
      ¬ IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ (cutVisit cuts i)
        (cutVisit cuts (i + 1)) →
      ∀ g g' : ℝ,
        ((∃ row : ℤ, g = phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) row ω) ∨
          g = referenceDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω) →
        ((∃ row : ℤ, g' = phasedRowDatum hPF hp hMoment hμ I o
            (γ.getVert (cutVisit cuts (i + 1))) row ω) ∨
          g' = referenceDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts (i + 1))) ω) →
        -((savingAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω : ℝ) +
          (errorAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω : ℝ)) ≤
          (rawCost (RealizedAccess.environment I o ω) I.f.h γ (cutVisit cuts i)
            (cutVisit cuts (i + 1)) - g' + g) / I.β) :
    ∀ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
      -((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).tunnel i +
        (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cutError i) ≤
        (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cost i := by
  have hg := sourceGeometry_run hPF hp hMoment hμ hnum I o
  unfold phasedRecordAt
  dsimp only
  refine toRecord_tunnel _ _ _ _ _ _ _ _ (bad_subset_halo hg _ _ (filter_subset _ _)) ?_
  intro i hi hb g g' hg' hg''
  exact htun i hi (fun h => hb (mem_filter.2 ⟨hi, h⟩)) g g' hg' hg''

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
