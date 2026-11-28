/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EventuallyMemEdgesOfIsGeodesicUpdate
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.GetVertEqOfIsGeodesicUpdate
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasureNoCompulsoryEdgeEqZeroAuxEvents

/-!
# Helpers for the compulsory-edge failure: lowering a late edge of the ray

Source: Part I, Section 9.

`exists_index_forall_mem_firstSteps_update`: for a ray `g` from `a` with Busemann function `B` equal to the limit of
the differences at `K`, there is an index `i₀` such that, for `i ≥ i₀` and `i < n`, if the `i`-th edge is heavy
(`> h`) then, for almost every fresh value `s ≤ l` of that edge, the lowered configuration `update ω e s` (positive
weights, unique geodesics) lies outside the event `A` and has the lowered edge in `D_n`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MeasureNoCompulsoryEdgeEqZeroAux

/-- A path with injective vertices leaves every finite set of sites: for large `i` neither endpoint of the `i`-th edge
lies in `Q`. -/
theorem eventually_not_mem_of_injective {g : ℕ → ℤ × ℤ} (hinj : Function.Injective g) (Q : Finset (ℤ × ℤ)) :
    ∀ᶠ i in atTop, g i ∉ Q ∧ g (i + 1) ∉ Q := by
  have hg : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  have h0 : ∀ᶠ i in atTop, g i ∉ Q := hg.eventually (Q.finite_toSet.compl_mem_cofinite)
  exact h0.and ((tendsto_add_atTop_nat 1).eventually h0)

/-- **Lowering a late heavy edge of the ray** (Part I, Section 9). -/
theorem exists_index_forall_mem_firstSteps_update {K : Set Plane} {Q X : Finset (ℤ × ℤ)} {ω : Config}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : ∀ x y, Tendsto (fun z => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K) (𝓝 (B x y)))
    {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) (hgB : IsBusemann ω g B) (hinj : Function.Injective g)
    {a : ℤ × ℤ} (hg0 : g 0 = a) (ha : a ∈ X) (l h : ℝ≥0) (hlh : l < h) (ν : Measure ℝ≥0)
    (hνl : ∀ᵐ s ∂ν, s ≤ l) (hνgood : ∀ e : Edge, ∀ᵐ s ∂ν, Good (Function.update ω e s)) :
    ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i < n → h < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ᵐ s ∂ν, R413.toEdge (g i) (g (i + 1)) ∈
        firstSteps K (noCompulsory K Q X) a n (Function.update ω (R413.toEdge (g i) (g (i + 1))) s) := by
  subst hg0
  obtain ⟨hadj, -⟩ := id hg
  obtain ⟨i₁, hi₁⟩ := eventually_mem_edges_of_isGeodesic_update ω K B hB g hg hgB X (h - l)
    (tsub_pos_of_lt hlh)
  obtain ⟨i₂, hi₂⟩ := eventually_atTop.1 (eventually_not_mem_of_injective hinj Q)
  refine ⟨max i₁ i₂, fun n i hi hin hheavy => ?_⟩
  have hi1 : i₁ ≤ i := le_trans (le_max_left _ _) hi
  have hi2 : i₂ ≤ i := le_trans (le_max_right _ _) hi
  obtain ⟨hgi, hgi'⟩ := hi₂ i hi2
  have hcoe : ((R413.toEdge (g i) (g (i + 1)) : Edge) : Sym2 (ℤ × ℤ)) = s(g i, g (i + 1)) :=
    R413.coe_toEdge (hadj i)
  have hQ : ∀ y ∈ Q, y ∉ ((R413.toEdge (g i) (g (i + 1)) : Edge) : Sym2 (ℤ × ℤ)) := by
    intro y hy hmem
    rw [hcoe, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hgi hy
    · exact hgi' hy
  filter_upwards [hνl, hνgood (R413.toEdge (g i) (g (i + 1)))] with s hs hgood
  have hlt : s + (h - l) < ω (R413.toEdge (g i) (g (i + 1))) :=
    lt_of_le_of_lt (by
      calc s + (h - l) ≤ l + (h - l) := add_le_add hs le_rfl
        _ = h := add_tsub_cancel_of_le hlh.le) hheavy
  have hforce := hi₁ i hi1 s hlt
  have hs' : s ≤ ω (R413.toEdge (g i) (g (i + 1))) := hs.trans (hlh.le.trans hheavy.le)
  refine ⟨?_, ?_⟩
  · intro hA
    refine hA _ hQ ?_
    refine (Filter.eventually_all_finset X).2 fun b hb => ?_
    exact (hforce b hb).mono fun z hz => ⟨(hgood.2 b z).exists, hz⟩
  · refine (hforce (g 0) ha).mono fun z hz => ⟨(hgood.2 (g 0) z).exists, fun p hp => ⟨i, hin, ?_⟩⟩
    have hpos := getVert_eq_of_isGeodesic_update ω g hg i s hs' hgood.1 hgood.2 p hp (hz p hp)
    rw [hcoe, hpos i (Nat.le_succ i), hpos (i + 1) le_rfl]

end AhlbergHoffman.Ordinary.MeasureNoCompulsoryEdgeEqZeroAux
