/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Record
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Good
public import AhlbergHoffman.Strict.R415.Integrator.HLocal

/-! # From one extraction per template to the H4 clause of a run

The probability statements on `I.Ω` are proved here, with the fields coming from the
integrator and access entering only through explicit hypotheses of this intermediate
theorem:

* the link arrays `W a j k = X^{(a)}_{j,k}/β` (from the integrator): measurable, column
  independent with period `q`, and each with the law of the slot-0 template `X a 0 / β`;
* the cut-gauge event `cut` (from access): measurable with failure probability at most
  `1/8`;
* the deterministic extraction `hext` on the metric and cut events, producing one
  `Record` per template whose losses are dominated by `tail a`.

The good field is the `goodSet` of these data. The conclusion is the
clause of `Integrator.H4` for the run.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- The clause of `Integrator.H4` for one run and one field record. -/
def H4Clause (I : Run P p S) (v : Fields I) : Prop :=
  MeasurableSet v.good ∧
    ENNReal.ofReal (1 / 2 : ℝ) ≤ I.Q F v.good ∧
    ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ a, ∀ ω ∈ v.good,
      ∃ l, ∃ D : P7.PieceData l,
        D.Valid I.plan.q ∧ I.plan.c * I.N ≤ D.linkCount ∧
        D.totalCost ≤ I.plan.e * I.N ∧
        (D.linkCount : ℝ) * (∫ ω, P7.clip M M (v.X a 0 ω / I.β) ∂I.Q F) -
          I.plan.e * I.N ≤ D.cappedSum M M ∧
        ((P7.exceptionalPieces D.regular D.links M).card : ℝ) ≤ I.plan.a₀ * I.N +
          I.plan.C * I.N *
            ((∑ a, (I.Q F {ω | M < max (-(v.X a 0 ω / I.β)) 0}).toReal) + I.plan.ν) ∧
        ENNReal.ofReal (∑ i, (P7.tailCharge I.plan.T (D.tunnel i) +
          P7.tailCharge I.plan.T (D.cutError i))) ≤ v.tail a ω

/-- Equal laws give equal integrals of a measurable test of the link. -/
theorem integral_comp_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hXY : Q.map X = Q.map Y)
    {g : ℝ → ℝ} (hg : Measurable g) : (∫ ω, g (X ω) ∂Q) = ∫ ω, g (Y ω) ∂Q := by
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, hXY,
    integral_map hY.aemeasurable hg.aestronglyMeasurable]

/-- **The H4 clause of one run from one extraction per template.** -/
theorem h4Clause_of_extraction (hPF : IsIIDWeights P F) (I : Run P p S) (v : Fields I)
    (W : Fin (I.plan.links : ℕ) → ℕ → ℤ → I.Ω → ℝ)
    (hWm : ∀ a i k, Measurable (W a i k))
    (hXm : ∀ a, Measurable (v.X a 0))
    (hWlaw : ∀ a i k, (I.Q F).map (W a i k) = (I.Q F).map (fun ω => v.X a 0 ω / I.β))
    (metric : Set Config) (cut : Set I.Ω) (hcut : MeasurableSet cut)
    (cols : Fin (I.plan.links : ℕ) → ℕ) {δ η ε d : ℝ}
    (hgood : v.good = goodSet World.weights P metric cut
      (rowBadSetAt (I.Q F) I.plan.M₀ I.plan.J W cols δ η ε d))
    (hmetric : P metricᶜ ≤ ENNReal.ofReal (1 / 8))
    (hcutp : I.Q F cutᶜ ≤ ENNReal.ofReal (1 / 8))
    (hrow : I.Q F (rowBadSetAt (I.Q F) I.plan.M₀ I.plan.J W cols δ η ε d) ≤ ENNReal.ofReal (1 / 4))
    (hM₀ : 0 ≤ I.plan.M₀) (hC : 0 ≤ I.plan.C)
    (hεe : ∀ a, ε * cols a ≤ I.plan.e * I.N) (hcolsC : ∀ a, (cols a : ℝ) ≤ I.plan.C * I.N)
    (hεν : ∀ a, ε * cols a ≤ I.plan.C * I.N * I.plan.ν)
    (hext : ∀ ω, World.weights ω ∈ metric → ω ∈ cut → ∀ a, ∃ E : Record,
      E.columns = cols a ∧
      E.Spec (fun j k => W a j k ω) I.plan.q (I.plan.e * I.N) (I.plan.a₀ * I.N) δ η d ∧
      I.plan.c * I.N ≤ (cols a : ℝ) - E.omitted.card ∧
      ENNReal.ofReal (∑ i, (P7.tailCharge I.plan.T (E.tunnel i) +
        P7.tailCharge I.plan.T (E.cutError i))) ≤ v.tail a ω) :
    H4Clause (F := F) I v := by
  have hrowm := measurableSet_rowBadSetAt (I.Q F) (M₀ := I.plan.M₀) (J := I.plan.J) hWm cols δ η ε d
  refine ⟨?_, ?_, ?_⟩
  · rw [hgood]
    exact measurableSet_goodSet World.measurable_weights hcut hrowm
  · rw [hgood]
    exact half_le_measure_goodSet (I.Q F) World.measurable_weights (map_weights_eq hPF I)
      hcut hrowm hmetric hcutp hrow
  intro M hM a ω hω
  rw [hgood] at hω
  obtain ⟨E, hcols, hspec, hcount, htail⟩ :=
    hext ω (mem_metric_of_mem_goodSet hω) (mem_cut_of_mem_goodSet hω) a
  have hεea := hεe a
  have hcolsCa := hcolsC a
  have hενa := hεν a
  rw [← hcols] at hεea hcolsCa hενa
  have hnot := not_mem_rowBad_of_mem_goodSet hω
  have hMpos : 0 ≤ M := hM₀.trans (P7.lower_bound_dyadicMenu hM₀ hM)
  have hXβ : Measurable (fun ω => v.X a 0 ω / I.β) := (hXm a).div_const _
  -- the stationary means of the two row tests are those of the template
  have hm : ∀ i k, (∫ ω, P7.clip M M ((fun _ i k ω => W a i k ω) 0 i k ω) ∂I.Q F) =
      ∫ ω, P7.clip M M (v.X a 0 ω / I.β) ∂I.Q F := fun i k =>
    integral_comp_eq_of_map_eq (hWm a i k) hXβ (hWlaw a i k) (P7.measurable_clip M M)
  have hp : ∀ i k, (∫ ω, P7.negativeIndicator M ((fun _ i k ω => W a i k ω) 0 i k ω) ∂I.Q F) =
      (I.Q F {ω | M < max (-(v.X a 0 ω / I.β)) 0}).toReal := by
    intro i k
    rw [integral_comp_eq_of_map_eq (hWm a i k) hXβ (hWlaw a i k)
      (P7.measurable_negativeIndicator M),
      P7.integral_negativeIndicator_eq_tail (I.Q F) _ hXβ hMpos, measureReal_def]
  have hpP : (I.Q F {ω | M < max (-(v.X a 0 ω / I.β)) 0}).toReal ≤
      ∑ a, (I.Q F {ω | M < max (-(v.X a 0 ω / I.β)) 0}).toReal :=
    Finset.single_le_sum (f := fun a => (I.Q F {ω | M < max (-(v.X a 0 ω / I.β)) 0}).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
  have hCN : 0 ≤ I.plan.C * I.N := mul_nonneg hC (Nat.cast_nonneg _)
  have hclip := not_rowBad_clip_of_not_memAt hnot hM a
  have hneg := not_rowBad_negative_of_not_memAt hnot hM a
  rw [← hcols] at hclip hneg
  obtain ⟨hvalid, hcost, hlink, hcap, hexc⟩ :=
    E.pieceData_clauses (I.Q F) (fun _ i k ω => W a i k ω) 0 ω hspec
      hclip hneg
      hm hp ENNReal.toReal_nonneg hpP hCN hεea le_rfl hcolsCa hενa
  refine ⟨E.k, E.toPieceData fun c r => W a c r ω, hvalid, ?_, hcost, hcap, hexc, htail⟩
  rw [hlink, hcols]
  exact hcount

end AhlbergHoffman.Strict.R415.Recipes.Extraction
