/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Measurability of the one-sided accumulation sets

Each accumulation condition is a countable
intersection of open unions, using radii `1/(n+1)`. The unions may be arbitrary;
no countability of the net is needed for their openness.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

namespace OneSidedLimitsAux

theorem continuous_r : Continuous Chart.r := by
  unfold Chart.r
  fun_prop

theorem measurableSet_chart_int (μ : PlaneNorm) (J : Chart) : MeasurableSet (J.int μ) :=
  (Convex.isClosed_setOf_isSupporting μ.2).measurableSet.inter
    (PartA.isOpen_slopeCCW J.ρr J.ρl).measurableSet

theorem measurableSet_accLeft {μ : PlaneNorm} {D Q : Set Slope} {J : Chart}
    (hD : MeasurableSet D) : MeasurableSet (accLeft μ D Q J) := by
  have heq : accLeft μ D Q J = D ∩ J.int μ ∩
      ⋂ n : ℕ, ⋃ q ∈ Q ∩ J.arc μ,
        {ρ | Chart.r ρ - 1 / (n + 1 : ℝ) < Chart.r q ∧ Chart.r q < Chart.r ρ} := by
    ext ρ
    simp only [accLeft, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨hρ, hJ, h⟩
      exact ⟨⟨hρ, hJ⟩, fun n => h _ (by positivity)⟩
    · rintro ⟨⟨hρ, hJ⟩, h⟩
      refine ⟨hρ, hJ, fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hlo, hhi⟩ := h n
      exact ⟨q, hq, by linarith only [hn, hlo], hhi⟩
  rw [heq]
  refine (hD.inter (measurableSet_chart_int μ J)).inter (MeasurableSet.iInter fun n => ?_)
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ =>
    (isOpen_lt (continuous_r.sub continuous_const) continuous_const).inter
      (isOpen_lt continuous_const continuous_r)

theorem measurableSet_accRight {μ : PlaneNorm} {D Q : Set Slope} {J : Chart}
    (hD : MeasurableSet D) : MeasurableSet (accRight μ D Q J) := by
  have heq : accRight μ D Q J = D ∩ J.int μ ∩
      ⋂ n : ℕ, ⋃ q ∈ Q ∩ J.arc μ,
        {ρ | Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + 1 / (n + 1 : ℝ)} := by
    ext ρ
    simp only [accRight, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨hρ, hJ, h⟩
      exact ⟨⟨hρ, hJ⟩, fun n => h _ (by positivity)⟩
    · rintro ⟨⟨hρ, hJ⟩, h⟩
      refine ⟨hρ, hJ, fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hlo, hhi⟩ := h n
      exact ⟨q, hq, hlo, by linarith only [hn, hhi]⟩
  rw [heq]
  refine (hD.inter (measurableSet_chart_int μ J)).inter (MeasurableSet.iInter fun n => ?_)
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ =>
    (isOpen_lt continuous_r continuous_const).inter
      (isOpen_lt continuous_const (continuous_r.add continuous_const))

end OneSidedLimitsAux

theorem Route.F214 : Stmt.F214 := by
  intro P _ hP μ _ Q _ J _
  have hD := (PartA.isCompact_slopeSet P hP).isClosed.measurableSet
  exact ⟨OneSidedLimitsAux.measurableSet_accLeft hD,
    OneSidedLimitsAux.measurableSet_accRight hD⟩

end AhlbergHoffman.A2.PartF
