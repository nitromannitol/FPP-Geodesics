/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Null measurability of the event of (C2)

For a chart arc `J = [ρ_ℓ, ρ_r]` (only (C1) is used) the single
rational bin `(ρ_ℓ, ρ_r)_J` lies in `int J` and contains every slope of `int J` (the order coordinate is
strictly monotone along the arc), so `{Sbi(ω) ∩ int J ≠ ∅} = ⋃_x {Qbi_{x,(ρ_ℓ,ρ_r)_J}(ω) ≠ ∅}`;
each member is Borel on the full Borel event of the measurability of the bin families, whence the countable union is Borel up to a null set.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ChartAux

/-- The order coordinate at the left end of the chart is below that of an interior slope. -/
theorem r_left_lt_of_mem_int (hF230 : Stmt.F230) {μ : PlaneNorm} {J : Chart}
    (hsl : IsSupporting μ J.ρl) (hC1 : J.C1 μ) {ρ : Slope} (hρ : ρ ∈ J.int μ) :
    Chart.r J.ρl < Chart.r ρ :=
  hF230 hC1 J.ρl ⟨hsl, Or.inl rfl⟩ ρ (J.int_subset_arc μ hρ)
    (Or.inl ⟨rfl, (PartA.slopeCCW_pairwise_ne hρ.2).2.1⟩)

/-- The order coordinate of an interior slope is below that at the right end of the chart. -/
theorem r_lt_right_of_mem_int (hF230 : Stmt.F230) {μ : PlaneNorm} {J : Chart}
    (hsr : IsSupporting μ J.ρr) (hC1 : J.C1 μ) {ρ : Slope} (hρ : ρ ∈ J.int μ) :
    Chart.r ρ < Chart.r J.ρr :=
  hF230 hC1 ρ (J.int_subset_arc μ hρ) J.ρr ⟨hsr, Or.inr (Or.inl rfl)⟩ (Or.inr hρ.2)

/-- The bin `(ρ_ℓ, ρ_r)_J` of a chart arc is a rational bin. -/
theorem isRationalBin_endpoints (hF230 : Stmt.F230) {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) : IsRationalBin μ Q J J.ρl J.ρr :=
  ⟨hJ.1, ⟨hJ.2.2.2.1, Or.inl rfl⟩, hJ.2.1, ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩,
    hF230 hJ.2.2.2.2.2 J.ρl ⟨hJ.2.2.2.1, Or.inl rfl⟩ J.ρr ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
      (Or.inl ⟨rfl, hJ.2.2.1.symm⟩)⟩

/-- The bin `(ρ_ℓ, ρ_r)_J` of a chart arc lies in `int J`. -/
theorem mem_int_of_mem_openBin_endpoints {μ : PlaneNorm} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ J.openBin μ J.ρl J.ρr) : ρ ∈ J.int μ := by
  obtain ⟨⟨hs, h | h | h⟩, h1, h2⟩ := hρ
  · rw [h] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [h] at h2
    exact absurd h2 (lt_irrefl _)
  · exact ⟨hs, h⟩

/-- The event `{Sbi(ω) ∩ int J ≠ ∅}` is the union over roots of the nonemptiness of `Qbi` in the
single bin `(ρ_ℓ, ρ_r)_J`. -/
theorem exists_bigeoSlope_mem_int_iff (hF230 : Stmt.F230) {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) (ω : Config) :
    (∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ) ↔
      ∃ x : Vertex, (Qbi₀ ω x (J.openBin μ J.ρl J.ρr)).Nonempty := by
  constructor
  · rintro ⟨x, ρ, ⟨q, hqi, hq, hq0, hlin⟩, hρ⟩
    exact ⟨x, q, mem_Qbi₀.2 ⟨hq0, hqi, hq, ρ,
      ⟨J.int_subset_arc μ hρ, r_left_lt_of_mem_int hF230 hJ.2.2.2.1 hJ.2.2.2.2.2 hρ,
        r_lt_right_of_mem_int hF230 hJ.2.2.2.2.1 hJ.2.2.2.2.2 hρ⟩, hlin⟩⟩
  · rintro ⟨x, q, hq⟩
    obtain ⟨hq0, hqi, hqb, ρ, hρ, hlin⟩ := mem_Qbi₀.1 hq
    exact ⟨x, ρ, ⟨q, hqi, hqb, hq0, hlin⟩, mem_int_of_mem_openBin_endpoints hρ⟩

end ChartAux

theorem Route.F223 (hF303 : Stmt.F303) (hF202 : Stmt.F202) (hF230 : Stmt.F230) : Stmt.F223 := by
  intro P _ hP μ hμ Q hQ J hJ
  obtain ⟨C, hC⟩ := hF202 P hP
  obtain ⟨Ω₁, -, hae, hmeas⟩ := hF303 P hP hμ hQ hC hJ
  have hbin := ChartAux.isRationalBin_endpoints hF230 hJ
  have hset : MeasurableSet (⋃ x : Vertex,
      {ω | ω ∈ Ω₁ ∧ (Qbi₀ ω x (J.openBin μ J.ρl J.ρr)).Nonempty}) :=
    MeasurableSet.iUnion fun x =>
      (hmeas x J.ρl J.ρr hbin [] (by simp [IsSimplePathFrom])).1
  refine hset.nullMeasurableSet.congr ?_
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hae] with ω hω
  rw [ChartAux.exists_bigeoSlope_mem_int_iff hF230 hJ ω]
  simp only [mem_iUnion, mem_ofPred_eq, hω, true_and]

end AhlbergHoffman.A2.PartF
