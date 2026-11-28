/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Multiplicity.PartitionLimitCells
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate

/-!
# Every heavy edge carries finitely many slopes

For `e₀ ∋ 0` and `H₀ ∈ ℕ` the heavy-edge count `N_{e₀}(H₀)` is a.e. measurable (a.e. the supremum of the
cell counts) with finite lower integral, so it is finite almost surely
(`ae_lt_top'`). Since `H_J(u; ω) < ∞` for the nine vertices `u ∈ K₁(0)`, for every `e₀ ∋ 0` with
`ω_{e₀} > t₀` some `H₀ ∈ ℕ` has `ω` in the heavy cone event, so the slope set of `e₀` is finite. A general edge
`e = e₀ + x` is moved to an edge at `0` by the lattice shift `θ_x`, which preserves `P` and the slope sets.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-- `K₁(0)` is finite. -/
theorem boxK_one_zero_finite : (boxK 1 (0 : Vertex)).Finite := by
  refine (Set.finite_Icc ((-1 : ℤ), (-1 : ℤ)) (1, 1)).subset ?_
  intro z hz
  simp only [mem_boxK, mem_cubeK, sub_zero] at hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have a1 : (-1 : ℤ) ≤ z.1 := by exact_mod_cast h1
  have a2 : z.1 ≤ 1 := by exact_mod_cast h2
  have a3 : (-1 : ℤ) ≤ z.2 := by exact_mod_cast h3
  have a4 : z.2 ≤ 1 := by exact_mod_cast h4
  exact ⟨⟨a1, a3⟩, ⟨a2, a4⟩⟩

/-- When the cone heights are finite and nonnegative, some natural number `n ≥ 1` bounds them on `K₁(0)`. -/
theorem exists_nat_bound_coneHeight {C : Canon} {J : Chart} {ω : Config}
    (h : ∀ z : Vertex, 0 ≤ coneHeight C J ω z ∧ coneHeight C J ω z < ⊤) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ u ∈ boxK 1 (0 : Vertex), coneHeight C J ω u ≤ ((n : ℝ) : EReal) := by
  have hev : ∀ u : Vertex, ∀ᶠ n : ℕ in atTop, coneHeight C J ω u ≤ ((n : ℝ) : EReal) := by
    intro u
    obtain ⟨h0, htop⟩ := h u
    have hne : coneHeight C J ω u ≠ ⊤ := htop.ne
    have hbot : coneHeight C J ω u ≠ ⊥ := fun hb => by
      rw [hb] at h0
      exact absurd h0 (by simp)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, coneHeight C J ω u = (x : EReal) :=
      ⟨_, (EReal.coe_toReal hne hbot).symm⟩
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [hx]
    exact EReal.coe_le_coe_iff.2 ((Nat.le_ceil x).trans (by exact_mod_cast hn))
  have hall := (eventually_all_finite boxK_one_zero_finite).2 fun u _ => hev u
  obtain ⟨n, hn, hn1⟩ := (hall.and (eventually_ge_atTop 1)).exists
  exact ⟨n, hn1, hn⟩

/-- A finite heavy-edge count gives a finite slope set. -/
theorem finite_slopesThroughEdge_of_lt_top {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H₀ : ℝ} {ω : Config}
    {e₀ : Edge} (hH : ω ∈ heavyConeEvent C J t₀ H₀ e₀) (h : heavyEdgeCount μ C J t₀ H₀ e₀ ω < ⊤) :
    (slopesThroughEdge μ J ω e₀).Finite := by
  unfold heavyEdgeCount at h
  rw [Set.indicator_of_mem hH] at h
  refine Set.encard_lt_top_iff.1 ?_
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon] at h
  simp at h

/-! ### Translation of the slope sets -/

theorem edgeTranslate_edgeTranslate_neg (x : Vertex) (e : Edge) :
    edgeTranslate x (edgeTranslate (-x) e) = e := by
  apply Subtype.ext
  change Sym2.map (fun y => y + x) (Sym2.map (fun y => y + -x) (e : Sym2 Vertex)) = e
  simp [Sym2.map_map]

/-- Bigeodesics of `θ_z ω` through `e₀` translate to bigeodesics of `ω` through `e₀ + z`, with the same slopes. -/
theorem slopesThroughEdge_latticeShift_subset (μ : PlaneNorm) (J : Chart) (ω : Config) (z : Vertex) (e₀ : Edge) :
    slopesThroughEdge μ J (latticeShift z ω) e₀ ⊆ slopesThroughEdge μ J ω (edgeTranslate z e₀) := by
  rintro ρ ⟨hρ, q, hqi, hqb, ⟨n, hn⟩, hlin⟩
  refine ⟨hρ, fun i => q i + z, fun a b h => hqi (add_right_cancel h),
    DetourCostAux.bigeodesic_translate ω z q hqb, ⟨n, ?_⟩, PartA.fixed_busemannLinearTo_shift hlin⟩
  have : (edgeTranslate z e₀ : Sym2 Vertex) = Sym2.map (fun y => y + z) (e₀ : Sym2 Vertex) := rfl
  rw [this, ← hn, Sym2.map_mk]

/-- The slopes of bigeodesics of `ω` through `e` are slopes of bigeodesics of `θ_x ω` through `e - x`. -/
theorem slopesThroughEdge_subset_latticeShift (μ : PlaneNorm) (J : Chart) (ω : Config) (x : Vertex) (e : Edge) :
    slopesThroughEdge μ J ω e ⊆ slopesThroughEdge μ J (latticeShift x ω) (edgeTranslate (-x) e) := by
  have h := slopesThroughEdge_latticeShift_subset μ J (latticeShift x ω) (-x) e
  have hc : latticeShift (-x) (latticeShift x ω) = ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  rwa [hc] at h

end MultiplicityAux

open MultiplicityAux

/-- **Every heavy edge carries finitely many slopes.** (Covariance of the cone height is not needed: the lattice shift is handled by the translation of the slope sets.) -/
theorem Route.F340 (hF339 : Stmt.F339) (hF338 : Stmt.F338) (hF330 : Stmt.F330) (hF232 : Stmt.F232) :
    Stmt.F340 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc
  have hcount : ∀ H₀ : ℕ, ∀ e₀ : Edge, ∀ᵐ ω ∂P, (1 ≤ (H₀ : ℝ) → (0 : Vertex) ∈ (e₀ : Sym2 Vertex) →
      heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω < ⊤) := by
    intro H₀ e₀
    by_cases hH : 1 ≤ (H₀ : ℝ)
    · by_cases h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)
      · have hmeas := aemeasurable_heavyEdgeCount hF330 hF338 hP hμ hQ hC hJ hc hH h0
        have hint : ∫⁻ ω, heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω ∂P ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hF339 P hP hμ hQ hC hJ hc hH h0)
        filter_upwards [ae_lt_top' hmeas hint] with ω hω _ _ using hω
      · exact Eventually.of_forall fun ω _ h => absurd h h0
    · exact Eventually.of_forall fun ω h => absurd h hH
  have hall := ae_all_iff.2 fun H₀ : ℕ => ae_all_iff.2 fun e₀ : Edge => hcount H₀ e₀
  have hG1 : ∀ᵐ ω ∂P, ∀ e₀ : Edge, (0 : Vertex) ∈ (e₀ : Sym2 Vertex) → t₀ < (ω e₀ : ℝ) →
      (slopesThroughEdge μ J ω e₀).Finite := by
    filter_upwards [hall, hF232 P hP hμ hQ hC hJ] with ω h1 h2 e₀ h0 ht
    obtain ⟨n, hn1, hn⟩ := exists_nat_bound_coneHeight h2
    exact finite_slopesThroughEdge_of_lt_top ⟨ht, hn⟩ (h1 n e₀ (by exact_mod_cast hn1) h0)
  have hshift : ∀ x : Vertex, ∀ᵐ ω ∂P, ∀ e₀ : Edge, (0 : Vertex) ∈ (e₀ : Sym2 Vertex) →
      t₀ < ((latticeShift x ω) e₀ : ℝ) → (slopesThroughEdge μ J (latticeShift x ω) e₀).Finite :=
    fun x => (TelescopingAux.measurePreserving_latticeShift hP x).quasiMeasurePreserving.ae hG1
  filter_upwards [ae_all_iff.2 hshift] with ω hω e he
  obtain ⟨x, hx⟩ : ∃ x : Vertex, x ∈ (e : Sym2 Vertex) :=
    ⟨(e : Sym2 Vertex).out.1, Sym2.out_fst_mem _⟩
  have h0 : (0 : Vertex) ∈ ((edgeTranslate (-x) e : Edge) : Sym2 Vertex) :=
    (Sym2.mem_map (f := fun y : Vertex => y + -x)).2 ⟨x, hx, add_neg_cancel x⟩
  have hlat : (latticeShift x ω) (edgeTranslate (-x) e) = ω e := by
    change ω (edgeTranslate x (edgeTranslate (-x) e)) = ω e
    rw [edgeTranslate_edgeTranslate_neg]
  exact (hω x (edgeTranslate (-x) e) h0 (by rw [hlat]; exact he)).subset
    (slopesThroughEdge_subset_latticeShift μ J ω x e)

end AhlbergHoffman.A2.PartF
