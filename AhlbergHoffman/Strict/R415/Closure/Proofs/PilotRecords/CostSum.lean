/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
import Mathlib.Tactic

/-! # The cost sum of the source record

The record's costs vanish on the halo. Off the halo they are the raw piece costs corrected by the
shared gauges at the two ends. The shared gauges are row or reference data, all within `λ n` of the
gauge centering. The raw costs of the geodesic's pieces are at least `-e`, at least
`c n` on bad pieces, and sum to at most `|x|^α + B + 2e` in the metric event (the raw clauses of
`geodesicSkeleton_bounds`; they do not involve the marked set or the rows). So the removed halo
pays a nonnegative cost, and the retained cost telescopes to at most `|x|^α + B + 2e + 2λn`
(`densityHalo_removed_cost_nonneg`, `piece_cost_telescope`). Divided by `β` this is at most
`e N` by the source-scale clause.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- **The retained cost of a density halo**: with raw costs at least `-εn`, at least `cn` on bad
pieces and of total at most `total`, and gauges within `λ n` of `ref`, the pieces outside the halo
cost at most `total + 2λn`. -/
theorem halo_retained_cost_le (m : ℕ) (Q : ℕ → ℝ) (B : Finset ℕ) (hB : B ⊆ range m)
    {θ n c ε lam total ref : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hn : 0 ≤ n) (hε : 0 ≤ ε)
    (hlam : 0 ≤ lam) (hsmall : 3 * (ε + 2 * lam) ≤ c * θ)
    (hraw : ∀ i ∈ range m, -ε * n ≤ Q i) (hbad : ∀ i ∈ B, c * n ≤ Q i)
    (htotal : (∑ i ∈ range m, Q i) ≤ total) (g : ℕ → ℝ)
    (hg : ∀ i ∈ range (m + 1), |g i - ref| ≤ lam * n) :
    (∑ i ∈ range m \ Geometry.densityHalo m B θ, (Q i - g (i + 1) + g i)) ≤
      total + 2 * lam * n := by
  have hgR : ∀ i ∈ range m, |g i - ref| ≤ lam * n ∧ |g (i + 1) - ref| ≤ lam * n := by
    intro i hi
    have hi' := mem_range.1 hi
    exact ⟨hg i (mem_range.2 (by omega)), hg (i + 1) (mem_range.2 (by omega))⟩
  have hremoved := Geometry.densityHalo_removed_cost_nonneg m B hB hθ hθ1 hn hε hlam hsmall Q g
    hraw hbad hgR
  have htel := Geometry.piece_cost_telescope Q g m
  have hsplit : (∑ i ∈ range m, (Q i - g (i + 1) + g i)) =
      (∑ i ∈ range m \ Geometry.densityHalo m B θ, (Q i - g (i + 1) + g i)) +
        ∑ i ∈ Geometry.densityHalo m B θ, (Q i - g (i + 1) + g i) := by
    rw [← sum_sdiff (Geometry.densityHalo_subset m B θ)]
  have hgm := hg m (mem_range.2 (Nat.lt_succ_self m))
  have hg0 := hg 0 (mem_range.2 (Nat.succ_pos m))
  rw [abs_le] at hgm hg0
  linarith

/-- The cost sum of a skeleton record is its retained cost divided by `β`. -/
theorem toRecord_cost_sum (K : PieceSkeleton) (J : ℕ) (R : Finset ℕ) {β : ℝ} (hβ : 0 < β)
    (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ) (Y E : ℕ → ℝ) {T : ℝ}
    (hret : (∑ i ∈ range K.m \ R, (K.raw i - K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) +
      K.gaugeAt (K.cleanSet J R) ghat gref i)) ≤ T) :
    (∑ i, (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).cost i) ≤ T / β := by
  change (∑ i : Fin K.m, (if (i : ℕ) ∈ R then 0 else (K.raw i -
    K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) + K.gaugeAt (K.cleanSet J R) ghat gref i) / β)) ≤ _
  rw [PieceSkeleton.sum_fin_ite K.m R (fun i => (K.raw i -
    K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) + K.gaugeAt (K.cleanSet J R) ghat gref i) / β),
    ← sum_div]
  exact div_le_div_of_nonneg_right hret hβ.le

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The template environment of a template of orientation `o` lies in the metric event of `o` on
the cut event. -/
theorem environment_mem_metricAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) {ω : I.Ω}
    (hω : ω ∈ cutAt hPF hp hMoment hμ I) (o : Fin 2) (a : Fin (I.plan.links : ℕ))
    (ha : Links.templateOrientation I a = o) :
    RealizedAccess.environment I o ω ∈ metricAt hPF hp hMoment hμ I o := by
  have h : templateEnv I a ω ∈ (toMeasurable P (metricAt hPF hp hMoment hμ I
      (Links.templateOrientation I a))ᶜ)ᶜ := Set.mem_iInter.1 hω.2 a
  have h' : templateEnv I a ω ∈ metricAt hPF hp hMoment hμ I (Links.templateOrientation I a) := by
    by_contra hc
    exact h (subset_toMeasurable P _ hc)
  subst ha
  exact h'

/-- **The cost sum of the source record**, from the gauge bounds at the cuts in the metric event. -/
theorem phasedRecord_cost_sum
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) (o : Fin 2)
    (γ : grid.Walk 0 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    (ω : I.Ω) (hmet : RealizedAccess.environment I o ω ∈ metricAt hPF hp hMoment hμ I o)
    (hgeo : walkCost (RealizedAccess.environment I o ω) γ =
      passageTime (RealizedAccess.environment I o ω) 0
        (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    (hlen : (γ.length : ℝ) ≤ lengthConstant P F μ (min p 2) *
      latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    {Mf N : ℕ} (hN : 0 < N)
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K (fineAt hPF hp hMoment hμ I o).H 0 γ.length N)
    (hres : ∀ s ∈ Set.Icc (cuts.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ s)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ (cuts.marks.time (Fin.last N))) <
        (fineAt hPF hp hMoment hμ I o).K)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (ref : ℝ)
    (href : ∀ i < N, |referenceDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω - ref| ≤
      (fineAt hPF hp hMoment hμ I o).lam * ((I.n : ℕ) : ℝ))
    (hrow : ∀ i < N, ∀ row : ℤ,
      |phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) row ω - ref| ≤
        (fineAt hPF hp hMoment hμ I o).lam * ((I.n : ℕ) : ℝ)) :
    (∑ i : Fin (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).k,
      (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).cost i) ≤ I.plan.e * (I.N : ℝ) := by
  obtain ⟨-, hsingle, hall⟩ := hmet
  have hg := sourceGeometry_run hPF hp hMoment hμ hnum I o
  obtain ⟨-, -, -, -, -, -, c7, c8, c9, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, c42, c43, -, c45, -, -, c48, -⟩ := hg
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -, -, -, -, -, -, c14, -⟩ :=
    hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  have hframe : sourceFrame I o = orientedFrame I.plan.g o :=
    ContinuousLinearEquiv.ext (funext (sourceFrame_apply I o))
  have hnR : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have he0 : 0 ≤ ((I.n : ℕ) : ℝ) ^ Geometry.extractionChi (min p 2) + 2 * muMax μ :=
    add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg zero_le_two (le_max_of_le_left (apply_nonneg μ.1 _)))
  have hbound := geodesicSkeleton_bounds I.f γ hgeo (sourceFrame I o) I.n.pos hN cuts c42 hres
    (hlen.trans c2) (by rw [hframe]; exact c45) hall hsingle c1 (by rw [hframe]; exact c43) c3 c4
    (range (N - 1)) (fun _ => 0) (q := ⌈2 * (fineAt hPF hp hMoment hμ I o).K⌉₊ + 1)
    (A := ((range (N - 1)).card : ℝ)) (V := 0) (Rmax := 0)
    (fun i hi hm => absurd hi hm) le_rfl
    (fun i hi hm _ => absurd (mem_range.2 (by omega)) hm) le_rfl (by simp) (by simp)
    (by rw [targetColumn_eq, hframe]; exact c14)
  unfold phasedRecordAt
  dsimp only
  refine (toRecord_cost_sum _ _ _ I.β_pos _ _ _ _ (T := latticeL1 (extractionTargetAt
      (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)) ^ Geometry.extractionChi (min p 2) +
      (fineAt hPF hp hMoment hμ I o).B + 2 * (((I.n : ℕ) : ℝ) ^ Geometry.extractionChi (min p 2) +
        2 * muMax μ) + 2 * (fineAt hPF hp hMoment hμ I o).lam * ((I.n : ℕ) : ℝ)) ?_).trans ?_
  · refine halo_retained_cost_le (ref := ref) _ _ _ (filter_subset _ _) c8 c48 hnR.le
      (div_nonneg he0 hnR.le) c9 c5 hbound.raw_lower hbound.raw_bad hbound.raw_total _ ?_
    intro i hi
    have hiN : i < N := by
      have := mem_range.1 hi
      change i < N - 1 + 1 at this
      omega
    exact PieceSkeleton.gaugeAt_mem _ _ _
      (fun h => {y : ℝ | h < N → |y - ref| ≤
        (fineAt hPF hp hMoment hμ I o).lam * ((I.n : ℕ) : ℝ)})
      (fun h r hh => hrow h hh r) (fun h hh => href h hh) i hiN
  · exact c6

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
