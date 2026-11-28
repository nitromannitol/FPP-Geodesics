/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.EdgeDefect
public import AhlbergHoffman.A2.PartE.Route.HitLine
public import AhlbergHoffman.A2.PartE.Route.PocketExitTight
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# The leaves of the record argument

Facts for the last step of the gap-emptiness theorem.

* `edgeDefect_sum_fieldRay_route`: along the trajectory `γ = γ_{u_σ(ω)}(x; ω)` every defect
  `Δ_a(γ_k, γ_{k+1}; ω)` is nonnegative (`B_a = b_0` is dominated) and the defect sum telescopes to
  `T_ω(x, γ_m) - B_a(x, γ_m)`: each step is a tight successor of `b_{u_σ}`, `b_{u_σ}` and `b_0` are additive,
  and `b_{u_σ}` calibrates the passage time along `γ`.
* `Ga_eq_cons_of_edgeDefect_eq_zero_route`: almost surely a zero-defect edge `(x, y)` is a tight successor of
  the common Busemann function `b_0 = B_a` of the coalescing family `G_a`, hence `y = G_a(x)_1` and
  `G_a(y) = G_a(x)[1, ∞)` (`coalescing_family_busemann`).
* `not_coalesce_Ga_sideRay_route`: on `Σ_good^+` the ends `end(G_a)` and `e^σ(χ)` are distinct in the cyclic
  order, while every `G_a(x)` coalesces with `G_a(0)`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- Telescoping of an additive cocycle along a path of vertices. -/
private theorem recordLeaves_sum_additive {B : Cocycle} (hB : Additive B) (γ : Ray) (m : ℕ) :
    ∑ k ∈ Finset.range m, B (γ k) (γ (k + 1)) = B (γ 0) (γ m) := by
  induction m with
  | zero =>
    have h0 : B (γ 0) (γ 0) = 0 := by
      have := hB (γ 0) (γ 0) (γ 0)
      linarith
    simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, hB (γ 0) (γ m) (γ (m + 1))]

/-- **The defect along a tight trajectory** (`edgeDefect_sum_fieldRay`). For a state `χ` with `ω ∈ Ω`, every vertex `x` and `m ∈ ℕ`, with
`γ = γ_{u_σ(ω)}(x; ω)`: each `Δ_a(γ_k, γ_{k+1}; ω) = ω_{γ_kγ_{k+1}} - B_a^ω(γ_k, γ_{k+1})` is `≥ 0`, and
`∑_{k<m} Δ_a(γ_k, γ_{k+1}; ω) = T_ω(x, γ_m) - B_a^ω(x, γ_m)` (`B_a = b_0`). `b_0` is additive and dominated, so
`Δ_a ≥ 0` (`cocycleDefect_nonneg`); the sum of the `ω_{γ_kγ_{k+1}} = b_{u_σ}(γ_k, γ_{k+1})` (every step is a tight
successor) and the sum of the `b_0(γ_k, γ_{k+1})` telescope, and `b_{u_σ}(x, γ_m) = T_ω(x, γ_m)`. -/
theorem edgeDefect_sum_fieldRay_route (P : Measure Config) {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (σ : Bool) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (x : Vertex) (m : ℕ) :
    (∀ k : ℕ, 0 ≤ edgeDefect D ξ.ω (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k)) ∧
      (∑ k ∈ Finset.range m,
          edgeDefect D ξ.ω (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k)) =
        (passageTime ξ.ω x (fieldRay G ξ.ω (sideTime D ξ σ) x m) : ℝ) - D.b ξ.ω 0 x (fieldRay G ξ.ω (sideTime D ξ σ) x m) := by
  have hV := hΩ.path ξ.ω hξ
  have hnu := pocketTight_sideTime_mem hΩ hξ σ
  have hIcc : sideTime D ξ σ ∈ Icc 0 (D.L ξ.ω) := Ioo_subset_Icc_self hnu.2
  have h0Icc : (0 : ℝ) ∈ Icc 0 (D.L ξ.ω) := ⟨le_rfl, hV.length_pos.le⟩
  obtain ⟨hstep, hcal, -⟩ := fieldRay_tight_bigeodesic_route P hΩ σ hξ x
  have hdef : ∀ k : ℕ, edgeDefect D ξ.ω (fieldRay G ξ.ω (sideTime D ξ σ) x k)
      (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k) =
      cocycleDefect ξ.ω (D.b ξ.ω 0) (fieldRay G ξ.ω (sideTime D ξ σ) x k)
        (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) := fun k =>
    (cocycleDefect_of_adj (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k)).symm
  refine ⟨fun k => ?_, ?_⟩
  · rw [hdef k]
    exact cocycleDefect_nonneg (fun y y' => hV.dominated 0 h0Icc y y') _ _
  · have hterm : ∀ k : ℕ, edgeDefect D ξ.ω (fieldRay G ξ.ω (sideTime D ξ σ) x k)
        (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) x k) =
        D.b ξ.ω (sideTime D ξ σ) (fieldRay G ξ.ω (sideTime D ξ σ) x k)
          (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) -
        D.b ξ.ω 0 (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) := by
      intro k
      obtain ⟨h, hk⟩ := hstep k
      unfold edgeDefect
      rw [hk]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib,
      recordLeaves_sum_additive (hV.additive _ hIcc) _ m,
      recordLeaves_sum_additive (hV.additive _ h0Icc) _ m, hcal m]
    rfl

/-- **A zero-defect edge is the first step of `G_a`** (`Ga_eq_cons_of_edgeDefect_eq_zero`). Almost surely in `ω`, for every lattice edge `(x, y)` with
`Δ_a(x, y; ω) = ω_{xy} - B_a^ω(x, y) = 0`: `G_a(x; ω)_1 = y` and `G_a(y; ω)_j = G_a(x; ω)_{j+1}` for all `j`. The
metric event, the rays of the coalescing family `G_a` and their coalescence hold almost surely, and `VariationPath` gives
`IsBusemann ω (G_a(0)) (b_0)`; `y` is a tight successor of `b_0` at `x`, and `coalescing_family_busemann` says
that the tight successors of the common Busemann function are the first steps of the family, which is compatible. -/
theorem Ga_eq_cons_of_edgeDefect_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ (x y : Vertex) (h : grid.Adj x y), edgeDefect D ω x y h = 0 →
      Ga ω x 1 = y ∧ ∀ j : ℕ, Ga ω y j = Ga ω x (j + 1) := by
  filter_upwards [hD.path, ae_isMetricConfig P hP, hGa.1.2.1, hGa.1.2.2.2] with ω hV hmet hray hcoal
  intro x y h hzero
  obtain ⟨-, hcompat, htight⟩ :=
    PartA.coalescing_family_busemann hmet hray hcoal (B := D.b ω 0) hV.left_busemann
  have hy : y = Ga ω x 1 := by
    refine (htight x y).1 ⟨h, ?_⟩
    unfold edgeDefect at hzero
    linarith
  refine ⟨hy.symm, fun j => ?_⟩
  rw [hy, hcompat x 1 j, add_comm]

/-- **The end order contradiction** (`not_coalesce_Ga_sideRay`). For `P_+`-almost every `χ ∈ Σ_good^+` (indeed for every `χ ∈ Σ_good^+`), no ray of the
canonical family `G_a` has the end of `g_0^σ(χ)`, i.e. `G_a(x; ω)` and `g_0^σ(χ)` do not coalesce for any root `x`.
`Σ_good^+` gives `EndsCCW (G_a 0) (g_0^σ) (G_b 0)`, which rotates to `EndsCCW (g_0^σ) (G_b 0) (G_a 0)`, so `g_0^σ` and
`G_a(0)` do not coalesce (`not_coalesce_of_endsCCW`); `G_a(x)` coalesces with `G_a(0)` at `ω ∈ Ω` (`IsFamilyAt`). -/
theorem not_coalesce_Ga_sideRay_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u → ∀ (σ : Bool) (x : Vertex),
      ¬ Coalesce (Ga ξ.ω x) (sideRay D G ξ σ 0) := by
  refine Filter.Eventually.of_forall fun ξ hξ σ x hc => ?_
  have hω : ξ.ω ∈ Ω := hξ.2.1
  have hfam := (hΩ.families ξ.ω hω).2.1
  have hmet := hΩ.metric ξ.ω hω
  have hends : EndsCCW (Ga ξ.ω 0) (sideRay D G ξ σ 0) (Gb ξ.ω 0) := by
    cases σ
    · exact hξ.2.2.2.2.2.1
    · exact hξ.2.2.2.2.2.2.1
  obtain ⟨y, hy⟩ := pocketTight_sideRay_eq (D := D) (G := G) ξ σ 0
  have hside : sideRay D G ξ σ 0 ∈ rays ξ.ω y := by
    rw [hy]
    exact (mem_gapRays.1 ((hΩ.graph_tight ξ.ω hω _ (pocketTight_sideTime_mem hΩ hω σ) y).2)).1
  have hGa0 : Ga ξ.ω 0 ∈ rays ξ.ω 0 := hfam.1 0
  have hcoal : Coalesce (Ga ξ.ω 0) (sideRay D G ξ σ 0) :=
    PartA.coalesce_trans (PartA.coalesce_symmetric (hfam.2.1 x 0)) hc
  exact PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hmet.1 hside.2)
    (Glue.isRay_planar hmet.1 hGa0.2) hends.rotate (PartA.coalesce_symmetric hcoal)

end AhlbergHoffman.A2.PartE
