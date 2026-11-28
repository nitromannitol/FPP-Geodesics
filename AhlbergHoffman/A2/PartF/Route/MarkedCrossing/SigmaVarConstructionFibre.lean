/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import AhlbergHoffman.A2.PartE.Route.DriftBox

/-!
# Bounds for marked current fibres

The slice profiles are measurable in time even for arbitrary data. The fibre
estimate therefore uses pullback upper bounds without global Borel hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Evaluation of the level measure of a fixed environment, for arbitrary length data. -/
theorem levelMeasure_dirac_apply (L : Config → ℝ) (ω : Config) (A : Set LevelBase) :
    levelMeasure (Measure.dirac ω) L A =
      ((volume.prod volume).restrict (Ioo 0 (L ω) ×ˢ univ)) (Prod.mk ω ⁻¹' A) := by
  unfold levelMeasure
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ω).restrict_map,
    (measurableEmbedding_prodMk_left ω).map_apply]
  congr 2
  ext p
  simp only [mem_preimage, levelWindow, mem_ofPred_eq, mem_prod, mem_Ioo, mem_univ, and_true]

/-- The fixed-environment outgoing set is Borel in time and level. -/
theorem measurable_outSet_section (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (i : Fin 4) : MeasurableSet (Prod.mk ω ⁻¹' OutSet L B i) := by
  have hp : ∀ x, Measurable (fun p : ℝ × ℝ => Profile B ω p.1 x) := fun x =>
    (measurable_deriv (fun t => B ω t 0 x)).comp measurable_fst
  have hs : Measurable (fun p : ℝ × ℝ => p.2) := measurable_snd
  change MeasurableSet {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < L ω) ∧
    (∀ x, Profile B ω p.1 x ≠ p.2) ∧
      p.2 < Profile B ω p.1 (corner 0 i) ∧ Profile B ω p.1 (corner 0 (i + 1)) < p.2}
  simp only [ofPred_and, ofPred_forall]
  exact ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    ((MeasurableSet.iInter fun x => (measurableSet_eq_fun (hp x) hs).compl).inter
      ((measurableSet_lt hs (hp _)).inter (measurableSet_lt (hp _) hs)))

/-- The mass of one outgoing occurrence is bounded by its absolute profile increment. -/
theorem levelMeasure_dirac_outSet_le (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (i : Fin 4) :
    levelMeasure (Measure.dirac ω) L (OutSet L B i) ≤
      ∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal
        |Profile B ω t (corner 0 (i + 1)) - Profile B ω t (corner 0 i)| := by
  rw [levelMeasure_dirac_apply, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.prod_apply (measurable_outSet_section L B ω i)]
  apply lintegral_mono
  intro t
  calc volume (Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' OutSet L B i)) ≤
      volume (Ioo (Profile B ω t (corner 0 (i + 1))) (Profile B ω t (corner 0 i))) :=
      measure_mono fun s hs => ⟨hs.2.2.2, hs.2.2.1⟩
    _ ≤ _ := by
      rw [Real.volume_Ioo]
      apply ENNReal.ofReal_le_ofReal
      exact (neg_le_abs _).trans' (by ring_nf; rfl)

/-- Total mass of a slice current, without joint measurability assumptions. -/
theorem currentMeasure_dirac_univ_le (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config) :
    currentMeasure (Measure.dirac ω) L B univ ≤
      ∑ i : Fin 4, ∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal
        |Profile B ω t (corner 0 (i + 1)) - Profile B ω t (corner 0 i)| := by
  unfold currentMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_le_sum
  intro i hi
  rw [Measure.map_apply (measurable_stateOf i) MeasurableSet.univ, preimage_univ]
  refine (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet).trans ?_
  rw [Set.image_univ, Subtype.range_coe]
  exact levelMeasure_dirac_outSet_le L B ω i

/-- Coordinate measurability of marked states. -/
theorem measurable_marked_coord (D : MarkedVarData) : Measurable (MarkedState.coord (D := D)) :=
  comap_measurable _

/-- Inserting a fixed mark is measurable. -/
theorem measurable_marked_mk (D : MarkedVarData) (ρ : Slope) :
    Measurable (MarkedState.mk (D := D) ρ) := by
  apply measurable_comap_iff.2
  exact CrossingState.coord_measurable.fst.prodMk (measurable_const.prodMk
    CrossingState.coord_measurable.snd)

/-- The environment projection is measurable. -/
theorem measurable_marked_env (D : MarkedVarData) : Measurable (fun ξ : MarkedState D => ξ.ω) :=
  (measurable_marked_coord D).fst

/-- The multi-slope profile estimate bounds the total fibre mass. -/
theorem markedKernel_univ_le {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {ω : Config}
    (hb : ∀ x y : Vertex, ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
      ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal
        |Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x| ≤
          ENNReal.ofReal (4 * (passageTime ω x y : ℝ))) :
    markedKernel P μ J O Ms Xb D ω univ ≤ 24 * ENNReal.ofReal (PartE.boxWeight ω 2) := by
  unfold markedKernel
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (measurable_marked_mk D _) MeasurableSet.univ, preimage_univ]
  calc
    _ ≤ ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∑ i : Fin 4, ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal
          |Profile (D.bAt ρ) ω t (corner 0 (i + 1)) - Profile (D.bAt ρ) ω t (corner 0 i)| :=
      ENNReal.tsum_le_tsum fun ρ => currentMeasure_dirac_univ_le _ _ ω
    _ = ∑ i : Fin 4, ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal
          |Profile (D.bAt ρ) ω t (corner 0 (i + 1)) - Profile (D.bAt ρ) ω t (corner 0 i)| := by
      simp only [← tsum_fintype (L := .unconditional _)]
      exact ENNReal.tsum_comm
    _ ≤ ∑ i : Fin 4, ENNReal.ofReal
        (4 * (passageTime ω (corner 0 i) (corner 0 (i + 1)) : ℝ)) :=
      Finset.sum_le_sum fun i _ => hb _ _
    _ ≤ ∑ _i : Fin 4, ENNReal.ofReal (4 * PartE.boxWeight ω 2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [PartE.driftBox_boxWeight_eq_edgeBoxWeight]
      apply PartE.passageTime_le_edgeBoxWeight
      · fin_cases i <;> norm_num [corner]
      · fin_cases i <;> norm_num [corner]
    _ ≤ 24 * ENNReal.ofReal (PartE.boxWeight ω 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      calc _ = 16 * ENNReal.ofReal (PartE.boxWeight ω 2) := by ring
           _ ≤ _ := by gcongr; norm_num

/-- A slice current is supported on its fixed environment, even for arbitrary data. -/
theorem currentMeasure_dirac_env_zero (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) {E : Set Config} (hE : MeasurableSet E) (hω : ω ∉ E) :
    currentMeasure (Measure.dirac ω) L B (crossingEnvironment L B ⁻¹' E) = 0 := by
  unfold currentMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Measure.map_apply (measurable_stateOf i) (measurable_crossingEnvironment hE)]
  apply le_antisymm _ (zero_le)
  refine (Measure.comap_apply_le _ _
    ((measurable_stateOf i) (measurable_crossingEnvironment hE)).nullMeasurableSet).trans ?_
  calc
    _ ≤ levelMeasure (Measure.dirac ω) L (Prod.fst ⁻¹' E) := by
      apply measure_mono
      rintro p ⟨q, hq, rfl⟩
      exact hq
    _ = 0 := by
      rw [levelMeasure_dirac_apply]
      have heq : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' E : Set LevelBase) = ∅ := by
        ext p
        simp only [mem_preimage, mem_empty_iff_false]
        exact iff_false_intro hω
      rw [heq, measure_empty]

/-- The marked fibre is likewise supported on its environment. -/
theorem markedKernel_env_zero (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xb : Set (Config × Slope)) (D : MarkedVarData) (ω : Config)
    {E : Set Config} (hE : MeasurableSet E) (hω : ω ∉ E) :
    markedKernel P μ J O Ms Xb D ω ((fun ξ : MarkedState D => ξ.ω) ⁻¹' E) = 0 := by
  unfold markedKernel
  rw [Measure.sum_apply _ ((measurable_marked_env D) hE)]
  apply ENNReal.tsum_eq_zero.mpr
  intro ρ
  rw [Measure.map_apply (measurable_marked_mk D ρ) ((measurable_marked_env D) hE)]
  exact currentMeasure_dirac_env_zero _ _ ω hE hω

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
