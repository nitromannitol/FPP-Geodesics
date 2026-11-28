/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability

/-!
# Borel events of the contour-graph construction

The domain `{ω ∈ Ω, u ∈ K(ω) ∩ (0, 𝔏(ω))}` of the
construction and the applicability events `{(ω, u) : R(ω) is an applicable lower (upper) bracket at u}` are
Borel in `(ω, u)`.

The parameter set `K(ω)` is the closure of `{0, 𝔏(ω)} ∪ range (τ ω)`, so `u ∈ K(ω)` is the countable
intersection over `k` of the countable unions of the events `|u - s| < 1 / (k + 1)` over `s` in the set; the
applicability events are countable unions over `n` of `{τ_n < u}` and the Borel order event of `PartD`
(`measurableSet_endsLE_comp`) at the Borel rays `G_a(0)`, `G_b(0)`, `σ_n`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartD

/-- A real number is in the closure of a set iff it is within `1 / (k + 1)` of the set for every `k`. -/
private theorem graphMeas_mem_closure_iff {S : Set ℝ} {u : ℝ} :
    u ∈ closure S ↔ ∀ k : ℕ, ∃ b ∈ S, dist u b < 1 / ((k : ℝ) + 1) := by
  rw [Metric.mem_closure_iff]
  refine ⟨fun h k => h _ (by positivity), fun h ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨b, hb, hd⟩ := h k
  exact ⟨b, hb, hd.trans hk⟩

/-- S6b: the domain of the construction is Borel. -/
theorem measurableSet_graphDomain (D : VarData) (hL : Measurable D.L)
    (hτ : ∀ n, Measurable fun ω => D.τ ω n) {Ω : Set Config} (hΩ : MeasurableSet Ω) :
    MeasurableSet {p : Config × ℝ | p.1 ∈ Ω ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)} := by
  have hu : Measurable fun p : Config × ℝ => p.2 := measurable_snd
  have hLp : Measurable fun p : Config × ℝ => D.L p.1 := hL.comp measurable_fst
  have hτp : ∀ n, Measurable fun p : Config × ℝ => D.τ p.1 n := fun n =>
    (hτ n).comp measurable_fst
  have hnodes : {p : Config × ℝ | p.2 ∈ D.nodes p.1} =
      ⋂ k : ℕ, ({p : Config × ℝ | dist p.2 0 < 1 / ((k : ℝ) + 1)} ∪
        {p : Config × ℝ | dist p.2 (D.L p.1) < 1 / ((k : ℝ) + 1)} ∪
        ⋃ n : ℕ, {p : Config × ℝ | dist p.2 (D.τ p.1 n) < 1 / ((k : ℝ) + 1)}) := by
    ext p
    simp only [mem_ofPred_eq, VarData.nodes, graphMeas_mem_closure_iff, mem_insert_iff, mem_range,
      mem_iInter, mem_union, mem_iUnion]
    refine forall_congr' fun k => ?_
    constructor
    · rintro ⟨b, hb | hb | ⟨n, rfl⟩, hd⟩
      · exact Or.inl (Or.inl (hb ▸ hd))
      · exact Or.inl (Or.inr (hb ▸ hd))
      · exact Or.inr ⟨n, hd⟩
    · rintro ((h | h) | ⟨n, h⟩)
      · exact ⟨0, Or.inl rfl, h⟩
      · exact ⟨D.L p.1, Or.inr (Or.inl rfl), h⟩
      · exact ⟨D.τ p.1 n, Or.inr (Or.inr ⟨n, rfl⟩), h⟩
  have hnodesM : MeasurableSet {p : Config × ℝ | p.2 ∈ D.nodes p.1} := by
    rw [hnodes]
    refine MeasurableSet.iInter fun k => ?_
    refine ((measurableSet_lt (hu.dist measurable_const) measurable_const).union
      (measurableSet_lt (hu.dist hLp) measurable_const)).union ?_
    exact MeasurableSet.iUnion fun n => measurableSet_lt (hu.dist (hτp n)) measurable_const
  have hset : {p : Config × ℝ | p.1 ∈ Ω ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)} =
      (Prod.fst ⁻¹' Ω) ∩ ({p : Config × ℝ | p.2 ∈ D.nodes p.1} ∩
        ({p : Config × ℝ | 0 < p.2} ∩ {p : Config × ℝ | p.2 < D.L p.1})) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_preimage]
  rw [hset]
  exact (hΩ.preimage measurable_fst).inter (hnodesM.inter
    ((measurableSet_lt measurable_const hu).inter (measurableSet_lt hu hLp)))

end AhlbergHoffman.A2.PartE
