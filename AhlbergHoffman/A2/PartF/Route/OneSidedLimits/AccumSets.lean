/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Chart.DomainNet
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# Accumulation in the chart coordinate

Compactness and the gap endpoint condition give
angular approximation on both sides of every slope outside the net.
Continuity and the strict monotonicity of the horizontal chart turn this into approximation in the chart coordinate.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartA

namespace OneSidedLimitsAux

theorem acc_both_of_not_mem_net (hF230 : Stmt.F230)
    {μ : PlaneNorm} {D Q : Set Slope} {J : Chart}
    (hDc : IsCompact D) (hDs : D ⊆ {r | IsSupporting μ r})
    (hQ : IsSlopeNet D Q) (hJ : IsChartArc μ Q J)
    {ρ : Slope} (hρD : ρ ∈ D) (hρJ : ρ ∈ J.int μ) (hρQ : ρ ∉ Q) :
    ρ ∈ accLeft μ D Q J ∩ accRight μ D Q J := by
  have hl := hJ.2.2.2.1
  have hr := hJ.2.2.2.2.1
  have hC1 := hJ.2.2.2.2.2
  have hself : slopeAngle J.ρl J.ρl = 2 * Real.pi :=
    (slopeAngle_eq_two_pi_iff hl hl).mpr rfl
  have hbounds : slopeAngle J.ρl J.ρr < slopeAngle J.ρl ρ ∧
      slopeAngle J.ρl ρ < 2 * Real.pi := by
    have hc := (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hr hρJ.1 hl).mp hρJ.2
    rw [hself] at hc
    have hrb := slopeAngle_mem (q := J.ρl) hr
    rcases hc with hc | hc | hc
    · exact hc
    · linarith only [hc.2, hrb.2]
    · linarith only [hc.1, hrb.2]
  have happ : ∀ ε > 0,
      (∃ q ∈ Q ∩ J.arc μ, Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ) ∧
      ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε := by
    intro ε hε
    have hc : Continuous Chart.r := by
      unfold Chart.r
      fun_prop
    obtain ⟨δ, hδ, hδall⟩ := ChartAux.exists_slopeAngle_neighborhood (q := J.ρl) hρJ.1
      (isOpen_Ioo.preimage hc) (show Chart.r ρ ∈ Ioo (Chart.r ρ - ε) (Chart.r ρ + ε) by
        constructor <;> linarith)
    let η := min δ (min (slopeAngle J.ρl ρ - slopeAngle J.ρl J.ρr)
      (2 * Real.pi - slopeAngle J.ρl ρ))
    have hη : 0 < η := lt_min hδ (lt_min (sub_pos.mpr hbounds.1) (sub_pos.mpr hbounds.2))
    obtain ⟨⟨a, haQ, ha₁, ha₂⟩, b, hbQ, hb₁, hb₂⟩ := ChartAux.exists_net_both_sides
      hDc hDs hQ hJ.1 hρD hρQ hη
    have ha := hDs (hQ.1 haQ)
    have hb := hDs (hQ.1 hbQ)
    have hηδ : η ≤ δ := min_le_left _ _
    have hηr : η ≤ slopeAngle J.ρl ρ - slopeAngle J.ρl J.ρr :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hηl : η ≤ 2 * Real.pi - slopeAngle J.ρl ρ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have haJ : a ∈ J.arc μ := by
      refine ⟨ha, Or.inr (Or.inr ?_)⟩
      apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hr ha hl).mpr
      rw [hself]
      exact Or.inl ⟨by linarith, ha₂.trans hbounds.2⟩
    have hbJ : b ∈ J.arc μ := by
      refine ⟨hb, Or.inr (Or.inr ?_)⟩
      apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hr hb hl).mpr
      rw [hself]
      exact Or.inl ⟨hbounds.1.trans hb₁, by linarith⟩
    have har := hδall a ha (by rw [abs_lt]; constructor <;> linarith)
    have hbr := hδall b hb (by rw [abs_lt]; constructor <;> linarith)
    have hra : Chart.r ρ < Chart.r a := by
      apply hF230 hC1 ρ (J.int_subset_arc μ hρJ) a haJ
      apply Or.inr
      apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) ha hρJ.1 hl).mpr
      rw [hself]
      exact Or.inl ⟨ha₂, hbounds.2⟩
    have hbrρ : Chart.r b < Chart.r ρ := by
      apply hF230 hC1 b hbJ ρ (J.int_subset_arc μ hρJ)
      apply Or.inr
      apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hρJ.1 hb hl).mpr
      rw [hself]
      exact Or.inl ⟨hb₁, by linarith⟩
    exact ⟨⟨b, ⟨hbQ, hbJ⟩, hbr.1, hbrρ⟩, ⟨a, ⟨haQ, haJ⟩, hra, har.2⟩⟩
  exact ⟨⟨hρD, hρJ, fun ε hε => (happ ε hε).1⟩,
    ⟨hρD, hρJ, fun ε hε => (happ ε hε).2⟩⟩

end OneSidedLimitsAux

theorem Route.F213 (hF230 : Stmt.F230) : Stmt.F213 := by
  intro P _ hP μ hμ Q hQ J hJ
  have hDs : slopeSet P ⊆ {r | IsSupporting μ r} := by
    rintro r ⟨G, hG⟩
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have happ : ∀ {ρ : Slope}, ρ ∈ slopeSet P → ρ ∈ J.int μ → ρ ∉ Q →
      ρ ∈ accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J :=
    OneSidedLimitsAux.acc_both_of_not_mem_net hF230 (isCompact_slopeSet P hP) hDs hQ hJ
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ
    exact happ hρ.1.1 hρ.2 (fun h => hρ.1.2 (Or.inr h))
  · rintro ρ ⟨hρ, hn⟩
    refine ⟨?_, hρ.2⟩
    by_contra h
    exact hn (happ hρ.1 hρ.2 h).1
  · rintro ρ ⟨hρ, hn⟩
    refine ⟨?_, hρ.2⟩
    by_contra h
    exact hn (happ hρ.1 hρ.2 h).2

end AhlbergHoffman.A2.PartF
