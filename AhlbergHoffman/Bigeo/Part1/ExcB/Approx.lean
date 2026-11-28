/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part1.ChartCoverBuildAux

/-!
# Approximation of a label from below in the chart order (step 4 of `exceptional_countable_cover`)

A label `ρ` of the arc other than the left endpoint is a limit of arc labels with smaller `r`; a dense subset
of the arc therefore has members `γ` with `r ρ - ε < r γ < r ρ`.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem exists_arc_lt_close (P : MeasureTheory.Measure Config)
    [MeasureTheory.IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)
    {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) (hlt : J.r J.ρl < J.r ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ' ∈ J.arc, J.r ρ - ε < J.r ρ' ∧ J.r ρ' < J.r ρ := by
  have hd := R418.Deductions.smooth hP hμ
  have he := frame_orth_swap J.F
  have hH : ∀ u ∈ Convex.contactArc μ.1 ρ, 0 < inner ℝ J.F.e₂ u := fun u hu =>
    lt_of_lt_of_le J.c_pos (J.sector_mem hρ hu).1
  obtain ⟨lo, hlo, hmax, ρn, hs, hlim, hlt', hpos, hlast⟩ :=
    Convex.exists_seq_from_below (μ := μ.1) μ.2 hd he (J.isSupporting_of_mem_arc hρ) hH
  have hr : Tendsto (fun n => J.r (ρn n)) atTop (𝓝 (J.r ρ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous.tendsto ρ).comp hlim
  have hε' : 0 < min ε (J.r ρ - J.r J.ρl) := lt_min hε (by linarith)
  obtain ⟨n, hn⟩ := (hr.eventually (lt_mem_nhds (show J.r ρ - min ε (J.r ρ - J.r J.ρl) < J.r ρ by
    linarith))).exists
  have hn1 := hlt' n
  have hn2 : min ε (J.r ρ - J.r J.ρl) ≤ ε := min_le_left _ _
  have hn3 : min ε (J.r ρ - J.r J.ρl) ≤ J.r ρ - J.r J.ρl := min_le_right _ _
  obtain ⟨d, hd'⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) (hs n)
  have hup : ρn n ∈ upperDual μ J.F := ⟨hs n, d, hd', (hpos n d hd').1⟩
  have hr1 : J.r (ρn n) < J.r ρ := hn1
  have hρr : J.r ρ ≤ J.r J.ρr := hρ.2.2
  have hl1 : J.r J.ρl ≤ J.r (ρn n) := by linarith
  have hl2 : J.r (ρn n) ≤ J.r J.ρr := by linarith
  exact ⟨ρn n, ⟨hup, hl1, hl2⟩, by linarith, hr1⟩

theorem exists_mem_dense_between (P : MeasureTheory.Measure Config)
    [MeasureTheory.IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)
    {D : Set (Plane →L[ℝ] ℝ)} (hdense : J.arc ⊆ closure D)
    {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) (hlt : J.r J.ρl < J.r ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ ∈ D, J.r ρ - ε < J.r γ ∧ J.r γ < J.r ρ := by
  obtain ⟨ρ', hρ', h1, h2⟩ := exists_arc_lt_close P hP μ hμ J hρ hlt ε hε
  set δ := min (J.r ρ' - (J.r ρ - ε)) (J.r ρ - J.r ρ') with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hcont : Continuous fun γ : Plane →L[ℝ] ℝ => J.r γ :=
    (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous
  have hU : IsOpen ((fun γ : Plane →L[ℝ] ℝ => J.r γ) ⁻¹' Set.Ioo (J.r ρ' - δ) (J.r ρ' + δ)) :=
    isOpen_Ioo.preimage hcont
  obtain ⟨γ, hγU, hγD⟩ := mem_closure_iff.1 (hdense hρ') _ hU ⟨by linarith, by linarith⟩
  have hδ1 : δ ≤ J.r ρ' - (J.r ρ - ε) := min_le_left _ _
  have hδ2 : δ ≤ J.r ρ - J.r ρ' := min_le_right _ _
  exact ⟨γ, hγD, by linarith [hγU.1], by linarith [hγU.2]⟩

end AhlbergHoffman.Bigeo.Part1
