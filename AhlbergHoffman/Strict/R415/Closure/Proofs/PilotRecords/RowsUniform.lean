/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Closure.Defs.LinkSupport
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Cascade
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
import Mathlib.Tactic

/-! # The simultaneous row event of the source runs

The witness takes the row and omission tolerances of orientation `0` below the row law's
(`rowTolerances` at the error `εch`), and every column count `columnsAt` is at least
the row law's threshold (a source-scale clause). The phased row columns are measurable and,
along each residue class of the row period `rowPeriod 66`, independent: two columns of one class are
at least `rowPeriod 66 = 2 · linkColumnRadius + 1` apart, so their local representatives
depend on disjoint coordinates (`phasedRows_iIndep`). The row law then bounds the probability of
the row event by `1/4` (`phasedRowBad_le`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

/-- Two distinct naturals with the same residue modulo `q` are at least `q` apart. -/
theorem le_abs_sub_of_mod_eq {q x y : ℕ} (h : x % q = y % q) (hne : x ≠ y) :
    (q : ℤ) ≤ |(x : ℤ) - y| := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hd : q ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).1 h
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  · have hd : q ∣ x - y := (Nat.modEq_iff_dvd' hlt.le).1 h.symm
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    rw [abs_of_nonneg (by omega)]
    omega

variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The phased row columns are independent along each residue class of the row period**:
columns of one class are more than `2 · linkColumnRadius` apart, so the local representatives of
their rows (the hypothesis `hloc`) depend on disjoint sets of coordinates. -/
theorem phasedRows_iIndep {S : Schedule μ} (I : Run P p S) (hH : I.plan.H = 66)
    (hloc : ∀ (o : Fin 2) (c : ℤ), ∃ Y : I.Ω → ℤ → ℝ,
      Measurable[World.observation (Gauges.columnSupport I
        (Gauges.worldKey WorldKind.primary o 0) c (linkColumnRadius I))] Y ∧
      Y =ᵐ[I.Q F] (fun ω k => Improvement.phasedRowValue hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) c k ω))
    (a : Fin (I.plan.links : ℕ)) (j : ℕ → ℤ) (s : Fin (rowPeriod 66 : ℕ)) :
    iIndepFun (fun i : {i : ℕ // i % (rowPeriod 66 : ℕ) = (s : ℕ)} =>
      Improvement.phasedRecipeRows hPF hp hMoment hμ I a i (j i)) (I.Q F) := by
  choose Y hYm hYae using hloc (Links.templateOrientation I a)
  let sigma : I.Coord → MeasurableSpace I.Ω :=
    fun i => MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance
  have hσ : ∀ i, sigma i ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
    fun i => (measurable_pi_apply i).comap_le
  have hi := (iIndepFun_iff_iIndep _ _ _).mp
    (Recipes.Integrator.LinkCoding.MomentEstimates.independent_coordinates (F := F) I)
  have hR : (linkColumnRadius I : ℤ) = 2323 := by
    simp only [linkColumnRadius, Improvement.phasedRadius, hH]
    norm_num
  have hq : ((rowPeriod 66 : ℕ+) : ℕ) = 4647 := rfl
  have hU := P4.iIndepFun_of_disjoint_supports sigma hσ hi
    (fun i : {i : ℕ // i % (rowPeriod 66 : ℕ) = (s : ℕ)} => Gauges.columnSupport I
      (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) ((i : ℕ) : ℤ)
      (linkColumnRadius I))
    (fun i i' hii' => Gauges.columnSupport_disjoint I _ _ _ _ (by
      have h1 := le_abs_sub_of_mod_eq (i.2.trans i'.2.symm) (fun h => hii' (Subtype.ext h))
      have hq' : (((rowPeriod 66 : ℕ+) : ℕ) : ℤ) = 4647 := by rw [hq]; norm_num
      linarith))
    (fun i ω => Y ((i : ℕ) : ℤ) ω (j i) / I.β)
    (fun i => ((measurable_pi_apply (j i)).comp (hYm ((i : ℕ) : ℤ))).div_const _)
  refine (iIndepFun_congr fun i => ?_).mp hU
  filter_upwards [hYae ((i : ℕ) : ℤ)] with ω hω
  change Y _ ω (j i) / I.β = Improvement.phasedRowValue hPF hp hMoment hμ I
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) _ (j i) ω / I.β
  rw [hω]

variable {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **The simultaneous row event of a source run has probability at most `1/4`**: the witness's
tolerances are below the row law's (`rowTolerances_spec`, `rowBadSetAt_mono`), the columns exceed
its threshold (a source-scale clause), and the phased rows are measurable (`hmeas`) and
independent along the residue classes of the row period (`phasedRows_iIndep`). -/
theorem phasedRowBad_le
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I)
    (hmeas : ∀ a i k, Measurable (Improvement.phasedRecipeRows hPF hp hMoment hμ I a i k))
    (hloc : ∀ (o : Fin 2) (c : ℤ), ∃ Y : I.Ω → ℤ → ℝ,
      Measurable[World.observation (Gauges.columnSupport I
        (Gauges.worldKey WorldKind.primary o 0) c (linkColumnRadius I))] Y ∧
      Y =ᵐ[I.Q F] (fun ω k => Improvement.phasedRowValue hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary o 0) c k ω)) :
    (I.Q F) (rowBadAt hPF hp hMoment hμ I) ≤ ENNReal.ofReal (1 / 4) := by
  have hM₀ : (1 : ℝ) ≤ I.plan.M₀ := NumericClauses3.plan_M₀_ge hPF hp hMoment hμ I.f I.request
  have hε : 0 < (fineAt hPF hp hMoment hμ I 0).ε :=
    NumericClauses3.fine_ε_pos hPF hp hMoment hμ I.f I.request 0
  obtain ⟨-, -, hlaw⟩ := rowTolerances_spec (zero_le_one.trans hM₀) I.plan.J (r := 2)
    (by norm_num) (rowPeriod 66) hε
  have hN : ∀ a, (rowTolerances I.plan.M₀ I.plan.J 2 (rowPeriod 66)
      (fineAt hPF hp hMoment hμ I 0).ε).2.2 ≤ columnsAt hPF hp hMoment hμ I a := by
    intro a
    have hsc : sourceScale (F := F) I (Links.templateOrientation I a)
        (shapeAt hPF hp hMoment hμ I (Links.templateOrientation I a))
        (fineAt hPF hp hMoment hμ I (Links.templateOrientation I a)) :=
      hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) _
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s23, -⟩ := hsc
    exact s23
  have hbad := hlaw (I.Q F) (Improvement.phasedRecipeRows hPF hp hMoment hμ I) hmeas
    (phasedRows_iIndep hPF hp hMoment hμ I rfl hloc) (columnsAt hPF hp hMoment hμ I) hN
  refine le_trans (measure_mono ?_) hbad
  exact rowBadSetAt_mono _ _ _ _ _ _ _
    ((NumericClauses3.fine_δ hPF hp hMoment hμ I.f I.request 0).trans_le (min_le_left _ _))
    ((NumericClauses3.fine_η hPF hp hMoment hμ I.f I.request 0).trans_le (min_le_left _ _))

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
