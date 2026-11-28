/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Obligations.Drift
public import AhlbergHoffman.A2.PartE.Obligations.Crossing
import AhlbergHoffman.A2.PartE.Route.PocketExit
import AhlbergHoffman.A2.PartE.Route.PocketExitTight
import AhlbergHoffman.A2.PartE.Route.RecurrentBound

/-!
# Pocket exit of `G_a(x̃_0^-)`

The third step of the gap-emptiness theorem.
The pockets are `pocketVertices` (`W_m`) and `outerVertices` (`U_m`) of the curve `pocketLine` (`Λ_m`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **`P_+(Σ_- ∪ Σ_+) = 1`.** The argument: for `χ ∈ Σ_good^+` satisfying the recurrent bound (`ae_recurrent_bound`), the pocket exit of `G_a(x̃_0^-)` gives vertices `w_N ∈ V(G_a(x̃_0^-)) ∩ (V(g_{-N}^-) ∪ V(g_{-N}^+))` for `N ≥ N_*(χ)`; tightness and the recurrent bound bound `(B_a - b_{t^±})(x̃_0^-, w_{N_k})`, so the divergence of the canonical rays makes `{w_{N_k}}` finite; a pigeonholed vertex `z_*` on infinitely many `g_{-N}^σ` puts `χ ∈ Σ_σ` (stabilization of the hit set, `mem_hitSet_of_frequently`). -/
theorem plusMeasure_compl_sigmaSet_union (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u false ∪ sigmaSet D G Gm Ga Gb Ω u true)ᶜ = 0 := by
  exact plusMeasure_compl_sigmaSet_union_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-! ### Step 3: pocket exit of `G_a(x̃_0^-)` and `P_+(Σ_- ∪ Σ_+) = 1` -/

/-- **The later crossed edges lie in the closed pocket** (cell form): for `P_+`-almost every `χ` and all crossing indices `m < n`, both endpoints `x̃_n^-`, `x̃_n^+` of the `n`-th crossed lattice edge lie in the closed pocket of `Λ_m = (g_m^+)⁻¹ ∪ ẽ_m ∪ g_m^-`, that is, in `W_m ∪ V(Λ_m)` (`pocketVertices ∪ range pocketLine`); in particular `x̃_0^- ∈ W̄_{-N} ∩ ℤ² = (W_{-N} ∩ ℤ²) ∪ V(g_{-N}^-) ∪ V(g_{-N}^+)` for every `N ≥ 1`. In the cell form no threshold `N_*(χ)` is needed (the crossed edges are lattice edges, pairwise distinct along the non-periodic orbit). The argument: `Γ` crosses `Λ_m` only at `p_m ∈ ẽ_m`, transversally and from the left of `Λ_m` to its right, so `Γ(p_m, ∞) ⊆ W_m ∪ Λ_m`. In detail: by `orbit_sides_route`, for `ξ ∈ Σ_cross` and `n > m`, `x̃_n^∓` are not on the left of `Λ_m`; by `sideRay_disjoint_pocketLine_isLine_route`, `Λ_m` is a lattice line, so a vertex off it is on its left or on its right (`Planar.isLeftOf_or_isRightOf`); and `P_+` is carried by `Σ_cross^+ ⊆ Σ_cross`. -/
theorem ae_mem_closedPocket_of_lt (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m n : ℤ, m < n →
      xMinus D ξ n ∈ pocketVertices D G ξ m ∪ range (pocketLine D G ξ m) ∧
        xPlus D ξ n ∈ pocketVertices D G ξ m ∪ range (pocketLine D G ξ m) := by
  exact ae_mem_closedPocket_of_lt_route P hD hΩ

/-- **The ray `G_a(x̃_0^-)` meets `Λ_m` in finitely many vertices**: for `P_+`-almost every `χ` and every `m ∈ ℤ`, the ray `G_a(x̃_0^-)` meets `Λ_m = (g_m^+)⁻¹ ∪ ẽ_m ∪ g_m^-` in finitely many vertices (`pocketLine`). This is the first half of the last claim of the crossing-system proposition. The argument: `G_a(x̃_0^-)` has the end `end(G_a)` (the family `G_a` coalesces at every `ω ∈ Ω`, field `families` of `IsContourEvent`), which is distinct from the ends `e^+(χ)`, `e^-(χ)` of `g_m^+`, `g_m^-` (`end(G_a) ≺ e^+ ≺ e^-` in `Σ_good^+`, which carries `P_+`), so `G_a(x̃_0^-)` coalesces with neither; `eventually_notMem_pocketLine_route` then puts its tail off `Λ_m`, and the intersection lies in a finite initial segment. -/
theorem ae_finite_range_Ga_inter_pocketLine (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ,
      (range (Ga ξ.ω (xMinus D ξ 0)) ∩ range (pocketLine D G ξ m)).Finite := by
  exact ae_finite_range_Ga_inter_pocketLine_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-- **The remote tail of `G_a(x̃_0^-)` lies in `U_m`:** for `P_+`-almost every `χ` and every `m ∈ ℤ`, the remote tail of `G_a(x̃_0^-)` lies in `U_m` (`outerVertices`, the vertices to the left of `Λ_m`): for all large `k`, `G_a(x̃_0^-)_k ∈ U_m`. This is the second half of the last claim of the crossing-system proposition. The argument: by the previous lemma the tail of `G_a(x̃_0^-)` is off the lattice line `Λ_m`, hence on one side of it, and the order `end(G_a) ≺ e^+(χ) ≺ e^-(χ) ≺ end(G_b)` of `Σ_good^+` gives the counterclockwise order of the ends of `(g_m^+, g_m^-, G_a(x̃_0^-))`. Then `eventually_isLeftOf_pocketLine_iff_route` applies with `c = G_a(x̃_0^-)`, which coalesces with neither `g_m^+` nor `g_m^-`, together with the end order of `goodSet`. -/
theorem ae_eventually_mem_outerVertices_Ga (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ, ∀ᶠ k : ℕ in atTop,
      Ga ξ.ω (xMinus D ξ 0) k ∈ outerVertices D G ξ m := by
  exact ae_eventually_mem_outerVertices_Ga_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-- **The pocket exit of `G_a(x̃_0^-)`:** for `P_+`-almost every `χ` and every `N ≥ 1` there are a sign `σ` and a lattice vertex `w_N` of `G_a(x̃_0^-)` lying on `g_{-N}^σ`, that is, `w_N ∈ V(G_a(x̃_0^-)) ∩ (V(g_{-N}^-) ∪ V(g_{-N}^+))` (`σ = false` is `-`, `sideRay`). The argument: by the closed-pocket lemma (`m = -N`, `n = 0`), `x̃_0^-` is in `W_{-N} ∪ V(Λ_{-N})`, `V(Λ_{-N}) = V(g_{-N}^-) ∪ V(g_{-N}^+)`; if `x̃_0^- ∈ V(Λ_{-N})` take `w_N := x̃_0^-`; otherwise `x̃_0^- ∈ W_{-N}`, the remote tail of `G_a(x̃_0^-)` lies in `U_{-N}`, and the lattice path `G_a(x̃_0^-)` from the right side of `Λ_{-N}` to its left side meets the line: otherwise `Planar.IsRightOf.of_walk` along `G_a(x̃_0^-)` would put a vertex of its remote tail on both sides of `Λ_{-N}`, which `PartB.Late.not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike` excludes (`Λ_{-N}` is the line of two tree-like rays, `pocketLine_eq_lineOfRays_route`). -/
theorem ae_exists_mem_Ga_inter_sideRay (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ, 1 ≤ N →
      ∃ σ : Bool, ∃ w ∈ range (Ga ξ.ω (xMinus D ξ 0)), w ∈ range (sideRay D G ξ σ (-(N : ℤ))) := by
  exact ae_exists_mem_Ga_inter_sideRay_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-- **The tightness cases:** let `χ` be a state with `ω ∈ Ω`, `σ` a sign, `N` an index and `M_0 ∈ ℝ` with `|(B_a - b_{u_σ})(x̃_0^-, y)| ≤ M_0` for the root `y = g_{-N}^σ(0)` of the ray `g_{-N}^σ` (`y = x̃_{-N}^-` for `σ = -`, `u_- = t^+`, and `y = x̃_{-N}^+` for `σ = +`, `u_+ = t^-`; `B_a = b_0`, `sideTime`). Then `(B_a - b_{u_σ})(x̃_0^-, w) ≤ M_0` for every vertex `w` of `g_{-N}^σ`. The argument: `g_{-N}^σ = γ_{u_σ}(y; ω)` is `b_{u_σ}`-tight (interior-graph proposition, `u_σ ∈ K(ω) ∩ (0, 𝔏(ω))`), so `b_{u_σ}(y, w) = T_ω(y, w) ≥ B_a(y, w)` (domination of `B_a = b_0`), and additivity of the cocycles gives `(B_a - b_{u_σ})(x̃_0^-, w) = (B_a - b_{u_σ})(x̃_0^-, y) + (B_a - b_{u_σ})(y, w) ≤ M_0`. -/
theorem sub_le_of_mem_range_sideRay (P : Measure Config) [IsProbabilityMeasure P]
    (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u)
    {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (σ : Bool) (N : ℕ) {M₀ : ℝ}
    (hM : |D.b ξ.ω 0 (xMinus D ξ 0) (sideRay D G ξ σ (-(N : ℤ)) 0) -
        D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) (sideRay D G ξ σ (-(N : ℤ)) 0)| ≤ M₀)
    {w : Vertex} (hw : w ∈ range (sideRay D G ξ σ (-(N : ℤ)))) :
    D.b ξ.ω 0 (xMinus D ξ 0) w - D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) w ≤ M₀ := by
  exact sub_le_of_mem_range_sideRay_route P hΩ hξ σ N hM hw

/-- **Finiteness and pigeonhole:** let `χ` be a state with `ω ∈ Ω`, `M_0 ∈ ℝ` and `S ⊆ ℕ` an infinite set of indices `N` for each of which there are a sign `σ` and a vertex `w` of `G_a(x̃_0^-)` on `g_{-N}^σ` with `(B_a - b_{u_σ})(x̃_0^-, w) ≤ M_0` (`B_a = b_0`, `u_- = t^+`, `u_+ = t^-`, `sideTime`). Then there are a sign `σ` and a vertex `z_*` lying on `g_{-N}^σ` for infinitely many `N`. The argument: by the divergence of the canonical rays at `x = x̃_0^-` (`ω ∈ Ω`, `u_σ ∈ K(ω) ∩ (0, 𝔏(ω))`), `(B_a - b_{u_σ})(x, z) → +∞` along `V(G_a(x))`, so `{z ∈ V(G_a(x)) : (B_a - b_{u_σ})(x, z) ≤ M_0}` is finite for both signs; hence the vertices `w_N`, `N ∈ S`, take finitely many values with their signs, and some pair `(σ, z_*)` occurs for infinitely many `N ∈ S`. -/
theorem exists_frequently_mem_sideRay (P : Measure Config) [IsProbabilityMeasure P]
    (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u)
    {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (M₀ : ℝ) (S : Set ℕ) (hS : S.Infinite)
    (hw : ∀ N ∈ S, ∃ σ : Bool, ∃ w ∈ range (Ga ξ.ω (xMinus D ξ 0)),
      w ∈ range (sideRay D G ξ σ (-(N : ℤ))) ∧
        D.b ξ.ω 0 (xMinus D ξ 0) w - D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) w ≤ M₀) :
    ∃ σ : Bool, ∃ z : Vertex, ∃ᶠ N : ℕ in atTop, z ∈ range (sideRay D G ξ σ (-(N : ℤ))) := by
  exact exists_frequently_mem_sideRay_route P hΩ hξ M₀ S hS hw

end AhlbergHoffman.A2.PartE
