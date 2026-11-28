/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.CurrentFibre
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# Three short facts for the corner argument

* `exists_isGapDirection_of_gap`: every gap `J = (a, b)` has a direction `u_J` (the corner theorem for gaps).
* `exists_isCanonicalFamily_neg`: `-a ∈ D` whenever `a ∈ D` (the quarter turn applied twice).
* `map_env_plusMeasure_ac_of_varParam`: `π_Ω # P_+ ≪ P`, from the fibre
  bound `currentMeasure_map_env_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- The direction `u_J` exists (the corner theorem for gaps). -/
theorem exists_isGapDirection_of_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∃ u : Plane, IsGapDirection μ a b u := by
  obtain ⟨p, hpμ, -, hint⟩ := AhlbergHoffman.A2.PartA.exists_corner_of_isGap P hP μ hμ hab
  exact ⟨‖p‖⁻¹ • p, p, hpμ,
    fun r hr hccw => (mem_supportSet.1 (hint r hr hccw).1).2, rfl⟩

/-- `-a ∈ D` whenever `a ∈ D` (the quarter-turn symmetry of `D`, Theorem A, applied twice), so `G_{-a}` exists. -/
theorem exists_isCanonicalFamily_neg (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a : Plane →L[ℝ] ℝ} (ha : a ∈ slopeSet P) :
    ∃ Gm : Config → Vertex → Ray, IsCanonicalFamily P Gm (-a) := by
  obtain ⟨r₁, hr₁, h₁⟩ := AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot P hP ha
  obtain ⟨r₂, hr₂, h₂⟩ := AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot P hP hr₁
  have hneg : r₂ = -a := by
    ext x
    rw [h₂, h₁, AhlbergHoffman.A2.PartA.planeRot_planeRot, map_neg]
    rfl
  rw [hneg] at hr₂
  exact hr₂

/-- `π_Ω # P_+ ≪ P`. -/
theorem map_env_plusMeasure_ac_of_varParam (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {Ω : Set Config}
    {u : Plane} :
    (plusMeasure P D Ω u).map (fun ξ : CrossState D => ξ.ω) ≪ P := by
  have hle := currentMeasure_map_env_le P hD.family hD.path
  have hac : plusMeasure P D Ω u ≪ currentMeasure P D.L D.b :=
    (cond_absolutelyContinuous (μ := crossMeasure P D Ω)).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hmap : (plusMeasure P D Ω u).map (crossingEnvironment D.L D.b) ≪
      (currentMeasure P D.L D.b).map (crossingEnvironment D.L D.b) :=
    hac.map measurable_crossingEnvironment
  exact hmap.trans ((Measure.absolutelyContinuous_of_le hle).trans
    (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)))

end AhlbergHoffman.A2.PartE
