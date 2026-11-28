/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

/-!
# Transferring almost-sure facts to the marked measures

Environment events (`∀ᵐ ω ∂P`) give a Borel full set `E` of environments with `ξ.ω ∈ E` for `M`-almost every `ξ`
(`exists_measurable_env`), hence for `M_var` and for `P_+`. Under the preserved `M_var` the events are transported
along the iterates `S^n` (`ae_markedIter`), so an invariant set which `M_var`-almost every state does not leave in
one step is not left along the whole orbit (`ae_markedIter_mem`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

section Transfer

variable {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)}
  {D : MarkedVarData} {M : Measure (MarkedState D)}

/-- A full environment event is carried by a Borel full set `E` of environments, and `M`-almost every state lies
over `E`. -/
theorem exists_measurable_env (hM : IsMarkedCurrent P μ J O Ms Xb D M) {Good : Config → Prop}
    (hGood : ∀ᵐ ω ∂P, Good ω) :
    ∃ E : Set Config, MeasurableSet E ∧ (∀ ω ∈ E, Good ω) ∧ ∀ᵐ ξ : MarkedState D ∂M, ξ.ω ∈ E := by
  obtain ⟨t, hts, htm, htz⟩ := exists_measurable_superset_of_null (ae_iff.1 hGood)
  refine ⟨tᶜ, htm.compl, fun ω hω => ?_, ?_⟩
  · by_contra hng
    exact hω (hts hng)
  · refine MarkedCrossingAux.ae_mem_of_markedCurrent hM
      (U := (fun ξ : MarkedState D => ξ.ω) ⁻¹' tᶜ) ((MarkedCrossingAux.measurable_marked_env D) htm.compl) ?_
    filter_upwards [compl_mem_ae_iff.2 htz] with ω hω ξ hξω _
    show ξ.ω ∈ tᶜ
    rw [hξω]
    exact hω

theorem ae_markedMeasure_of_ae {p : MarkedState D → Prop} (h : ∀ᵐ ξ ∂M, p ξ) :
    ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), p ξ :=
  ae_restrict_of_ae h

theorem ae_markedPlusMeasure_of_ae_markedMeasure {p : MarkedState D → Prop}
    (h : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), p ξ) :
    ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), p ξ := by
  have hac : markedPlusMeasure P μ J O Ms Xb D M ≪ markedMeasure P μ J O Ms Xb D M := by
    unfold markedPlusMeasure ProbabilityTheory.cond
    exact Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  exact hac.ae_le h

/-- A full environment event holds at the environment of `P_+`-almost every state. -/
theorem ae_markedPlusMeasure_env (hM : IsMarkedCurrent P μ J O Ms Xb D M) {Good : Config → Prop}
    (hGood : ∀ᵐ ω ∂P, Good ω) :
    ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), Good ξ.ω := by
  obtain ⟨E, -, hEg, hEae⟩ := exists_measurable_env hM hGood
  have h1 : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ.ω ∈ E := ae_markedMeasure_of_ae hEae
  filter_upwards [ae_markedPlusMeasure_of_ae_markedMeasure h1] with ξ hξ
  exact hEg _ hξ

end Transfer

theorem markedGood_subset_markedSigma (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    markedGood P μ C J O Ms Xint D G ⊆ markedSigma P μ J O Ms Xint D :=
  (markedSigmaPlus_subset_markedSigma P μ J O Ms Xint D).trans' (markedGood_subset_markedSigmaPlus P μ C J O Ms Xint D G)

section Iterates

variable {D : MarkedVarData}

theorem markedIter_natCast (ξ : MarkedState D) (k : ℕ) : markedIter D (k : ℤ) ξ = (markedStep D)^[k] ξ := by
  rw [markedIter_of_nonneg (Int.natCast_nonneg k)]
  simp

theorem markedIter_neg_natCast (ξ : MarkedState D) (k : ℕ) :
    markedIter D (-(k : ℤ)) ξ = (markedBack D)^[k] ξ := by
  cases k with
  | zero => simp [markedIter_zero]
  | succ k =>
    rw [markedIter_of_neg (by omega)]
    simp

/-- An almost-sure event of a measure preserved by `S` and `S⁻¹` holds at every iterate `S^n ξ`. -/
theorem ae_markedIter {ν : Measure (MarkedState D)} (hs : AEMeasurable (markedStep D) ν)
    (hb : AEMeasurable (markedBack D) ν) (hs' : Measure.map (markedStep D) ν = ν)
    (hb' : Measure.map (markedBack D) ν = ν) {p : MarkedState D → Prop} (hp : ∀ᵐ ξ ∂ν, p ξ) :
    ∀ᵐ ξ ∂ν, ∀ n : ℤ, p (markedIter D n ξ) := by
  have hstep : ∀ k : ℕ, ∀ᵐ ξ ∂ν, p ((markedStep D)^[k] ξ) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      have h1 : ∀ᵐ y ∂(Measure.map (markedStep D) ν), p ((markedStep D)^[k] y) := by
        rw [hs']; exact ih
      filter_upwards [ae_of_ae_map hs h1] with ξ hξ
      rwa [Function.iterate_succ_apply]
  have hback : ∀ k : ℕ, ∀ᵐ ξ ∂ν, p ((markedBack D)^[k] ξ) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      have h1 : ∀ᵐ y ∂(Measure.map (markedBack D) ν), p ((markedBack D)^[k] y) := by
        rw [hb']; exact ih
      filter_upwards [ae_of_ae_map hb h1] with ξ hξ
      rwa [Function.iterate_succ_apply]
  rw [ae_all_iff]
  intro n
  by_cases hn : 0 ≤ n
  · filter_upwards [hstep n.toNat] with ξ hξ
    rwa [markedIter_of_nonneg hn]
  · filter_upwards [hback (-n).toNat] with ξ hξ
    rwa [markedIter_of_neg (not_le.1 hn)]

/-- If `M_var`-almost every state stays in `S` iff its image does, `M_var`-almost every state of `S` has its whole
orbit in `S`. -/
theorem ae_markedIter_mem {ν : Measure (MarkedState D)} (hs : AEMeasurable (markedStep D) ν)
    (hb : AEMeasurable (markedBack D) ν) (hs' : Measure.map (markedStep D) ν = ν)
    (hb' : Measure.map (markedBack D) ν = ν) {S : Set (MarkedState D)}
    (hI : ∀ᵐ ξ ∂ν, (markedStep D ξ ∈ S ↔ ξ ∈ S) ∧ (markedBack D ξ ∈ S ↔ ξ ∈ S)) :
    ∀ᵐ ξ ∂ν, ξ ∈ S → ∀ n : ℤ, markedIter D n ξ ∈ S := by
  filter_upwards [ae_markedIter hs hb hs' hb' hI] with ξ hξ hξS n
  have hfwd : ∀ k : ℕ, (markedStep D)^[k] ξ ∈ S := by
    intro k
    induction k with
    | zero => exact hξS
    | succ k ih =>
      have := (hξ (k : ℤ)).1
      rw [markedIter_natCast] at this
      rw [Function.iterate_succ_apply']
      exact this.2 ih
  have hbwd : ∀ k : ℕ, (markedBack D)^[k] ξ ∈ S := by
    intro k
    induction k with
    | zero => exact hξS
    | succ k ih =>
      have := (hξ (-(k : ℤ))).2
      rw [markedIter_neg_natCast] at this
      rw [Function.iterate_succ_apply']
      exact this.2 ih
  by_cases hn : 0 ≤ n
  · rw [markedIter_of_nonneg hn]; exact hfwd _
  · rw [markedIter_of_neg (not_le.1 hn)]; exact hbwd _

end Iterates

end MarkedRecordAux

end AhlbergHoffman.A2.PartF
