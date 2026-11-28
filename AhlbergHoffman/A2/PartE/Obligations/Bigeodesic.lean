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
import AhlbergHoffman.A2.PartE.Route.HitCovariant
import AhlbergHoffman.A2.PartE.Route.HitLine
import AhlbergHoffman.A2.PartE.Route.HitLineUnique
import AhlbergHoffman.A2.PartE.Route.LineCore
import AhlbergHoffman.A2.PartE.Route.SigmaMeasure

/-!
# The canonical `S`-covariant bigeodesic

The contour-bigeodesic lemma: the hit set `Λ_*^σ` is `hitSet`, `Σ_σ` is `sigmaSet`, `u_σ` is `sideTime`, `succ_χ` is `lineSucc`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **Stabilization of the hit set.** For `χ ∈ Σ_good^+`, a sign `σ` and a vertex `z_*` lying on `g_{-N}^σ(χ)` for infinitely many `N`, `z_* ∈ Λ_*^σ(χ)`. The argument: the trapping property of the crossing-system proposition (the first common vertex of `g_{m_1}^σ` and `g_{m_2}^σ` lies on `g_n^σ` for `m_1 < n < m_2`) puts `z_*` on `g_{-N}^σ` for every `N ≥ N_1`. -/
theorem mem_hitSet_of_frequently (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {z : Vertex}
    (hz : ∃ᶠ N : ℕ in atTop, z ∈ range (sideRay D G ξ σ (-(N : ℤ)))) :
    z ∈ hitSet D G ξ σ := by
  exact mem_hitSet_of_frequently_route P hΩ hξ σ hz

/-- **Shift covariance of the hit set.**
For `P_+`-almost every `χ` and every `n ∈ ℤ`, `Λ_*^σ(S^n χ) = Λ_*^σ(χ) - z_n(χ)` (`S^n = crossIter`, `z_n = zPos`,
`Λ - z = {x - z : x ∈ Λ}`). The argument: `g_m^σ(S^n χ) = g_{m+n}^σ(χ) - z_n(χ)` for all `m, n ∈ ℤ` (the ray
covariance of the crossing-system proposition along the orbit), and the shift `N ↦ N - n` of the index in the liminf
defining `Λ_*^σ` (the first `|n|` indices do not matter). The ray covariance is `ae_crossIter_covariant`: `g_m^σ(S^j χ) = g_{m+j}^σ(χ) - z_j(χ)` for all `j, m ∈ ℤ`, `M`-almost surely, hence `P_+`-almost surely. The statement is
`P_+`-almost sure because `S`, `S⁻¹` are the marked shifts only where the translated profile law `TransAt` holds (it holds
almost surely for the level measure; off it the maps are the identity). -/
theorem hitSet_crossIter (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) (σ : Bool) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℤ,
      hitSet D G (crossIter D n ξ) σ = (fun v => v - zPos D ξ n) '' hitSet D G ξ σ := by
  exact hitSet_crossIter_route P hP hD hΩ u σ

/-- **Borel measurability of the vertex sets of the rays.** For every `v ∈ ℤ²`, `n ∈ ℤ` and sign `σ`, the set `{χ : v ∈ V(g_n^σ(χ))}` is Borel. The
argument: `V(g) = ⋃_k {g(k)}`, and every vertex `g_n^σ(χ)(k)` is a Borel function of `χ` (`t^±` is Borel by the parametrization lemma, the
arrow field `𝒢_u(ω)` is Borel in `(ω, u)` at every vertex by the interior-graph proposition, `x̃_n^σ` is Borel as `S^{±1}` are), so
`{v ∈ V(g_n^σ)}` is a countable union of preimages of a point. This uses `measurable_sideRay`: `χ ↦ g_n^σ(χ)(k)`
is Borel for all `n`, `k`. -/
theorem measurableSet_mem_range_sideRay (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (v : Vertex) (n : ℤ) :
    MeasurableSet {ξ : CrossState D | v ∈ range (sideRay D G ξ σ n)} := by
  exact measurableSet_mem_range_sideRay_route P hD hG σ v n

/-- **Measurability and invariance of `Σ_σ`.** `Σ_σ = {χ ∈ Σ_good^+ : Λ_*^σ(χ) ≠ ∅}` is a Borel
set, and it is `S`-invariant: `P_+`-almost surely `χ ∈ Σ_σ ↔ S χ ∈ Σ_σ` and `χ ∈ Σ_σ ↔ S⁻¹ χ ∈ Σ_σ`. The argument:
`Σ_σ = Σ_good^+ ∩ ⋃_{v ∈ ℤ²} {v ∈ Λ_*^σ(χ)}` is Borel by the measurability of the vertex sets of the rays and the Borel set `Σ_good^+`; at almost every `χ`, `χ`
and `S^{±1} χ` lie in `Σ_good^+` (almost sure membership in `Σ_good^+` and measure preservation) and `Λ_*^σ(S^{±1} χ) = Λ_*^σ(χ) - z_{±1}(χ)` (shift covariance of the hit set),
so nonemptiness is preserved. (Almost sure rather than pathwise: `S^{±1}` are the marked shifts only where `TransAt` holds.) -/
theorem sigmaSet_measurable_ae_invariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    MeasurableSet (sigmaSet D G Gm Ga Gb Ω u σ) ∧
      ∀ᵐ ξ ∂(plusMeasure P D Ω u), (crossStep D ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ ↔ ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) ∧
        (crossBack D ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ ↔ ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) := by
  exact sigmaSet_measurable_ae_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ

/-- **The trapping property**, in the
form used by the stabilization arguments (convexity of the vertex sets). For `χ ∈ Σ_good^+`, a sign `σ`, integers
`m₁ < n < m₂` and a vertex `z` lying on both `g_{m₁}^σ` and `g_{m₂}^σ`, `z` lies on `g_n^σ`. The argument:
the first common vertex `w_*` of `g_{m₁}^σ` and `g_{m₂}^σ` (the first vertex of `g_{m₁}^σ` on `g_{m₂}^σ`; `z` is such a
vertex, so `w_*` precedes or equals `z` along `g_{m₁}^σ`) lies on `g_n^σ` (the Jordan trapping of the crossing-system proposition, via `α` for `σ = -` and `α⁺` for `σ = +`), and `g_n^σ`, `g_{m₁}^σ` are trajectories of the single graph
`𝒢_{u_σ(ω)}(ω)`, so `g_n^σ` follows `g_{m₁}^σ[w_*, ∞) ∋ z` after `w_*`. The input is the trapping fact: the first vertex of
`g_{m₁}^σ` that lies on `g_{m₂}^σ` lies on `g_n^σ`; `Σ_good^+` is used pathwise, as in the stabilization of the hit set. -/
theorem mem_range_sideRay_of_mem_of_mem (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂) {z : Vertex}
    (hz₁ : z ∈ range (sideRay D G ξ σ m₁)) (hz₂ : z ∈ range (sideRay D G ξ σ m₂)) :
    z ∈ range (sideRay D G ξ σ n) := by
  exact mem_range_sideRay_of_mem_of_mem_route P hΩ hξ σ h₁ h₂ hz₁ hz₂

/-- **Successor and segment closure.** For every state `χ` and sign `σ`: if `v ∈ Λ_*^σ(χ)` then its
`𝒢_{u_σ(ω)}(ω)`-successor `succ_χ(v)` lies in `Λ_*^σ(χ)`; and any two vertices `v₁, v₂ ∈ Λ_*^σ(χ)` are joined by a
`𝒢_{u_σ(ω)}(ω)`-segment (in one of the two orders) all of whose vertices lie in `Λ_*^σ(χ)`. The argument:
for `N ≥ N_0(v)` the vertex `v` lies on the trajectory `g_{-N}^σ` of the arrow field `𝒢_{u_σ(ω)}(ω)`, which contains
`succ_χ(v)` after `v`; two vertices of `Λ_*^σ` lie on one trajectory `g_{-N}^σ` for large `N`, so one of them is
reached from the other along `𝒢_u(ω)` (`fieldRay_add`), and the segment lies in `Λ_*^σ` by the first part. -/
theorem lineSucc_mem_hitSet_segment (D : VarData) (G : ContourField) (ξ : CrossState D) (σ : Bool) :
    (∀ v ∈ hitSet D G ξ σ, lineSucc D G ξ σ v ∈ hitSet D G ξ σ) ∧
      ∀ v₁ ∈ hitSet D G ξ σ, ∀ v₂ ∈ hitSet D G ξ σ,
        (∃ k : ℕ, fieldRay G ξ.ω (sideTime D ξ σ) v₁ k = v₂ ∧ ∀ i : ℕ, i ≤ k → fieldRay G ξ.ω (sideTime D ξ σ) v₁ i ∈ hitSet D G ξ σ) ∨
          ∃ k : ℕ, fieldRay G ξ.ω (sideTime D ξ σ) v₂ k = v₁ ∧ ∀ i : ℕ, i ≤ k → fieldRay G ξ.ω (sideTime D ξ σ) v₂ i ∈ hitSet D G ξ σ := by
  exact lineSucc_mem_hitSet_segment_route D G ξ σ

/-- **The entry neighbours of a hit vertex.** Let `χ ∈ Σ_good^+` and `v ∈ Λ_*^σ(χ)`.
(a) There is `N_1` such that for all `N ≥ N_1` the trajectory `g_{-N}^σ` enters `v` from a neighbour: `v = g_{-N}^σ(k+1)`
for some `k` (so `u_N = g_{-N}^σ(k)` satisfies `succ_χ(u_N) = v`). (b) The entry neighbour is convex in `N`: if
`N' < N'' < N'''` and `v = g_{-N}^σ(k_N + 1)` for `N ∈ {N', N'', N'''}` with `g_{-N'}^σ(k_{N'}) = g_{-N'''}^σ(k_{N'''})`,
then `g_{-N''}^σ(k_{N''}) = g_{-N'}^σ(k_{N'})` (so `N ↦ u_N` takes each of its at most four values on an interval of
`N` and changes value at most three times). The argument: (a) `|x̃_{-N}^σ| → ∞` (velocity `c u_J` with `c > 0`
in `Σ_good^+`, `u_J ≠ 0`) gives `v ≠ x̃_{-N}^σ` for `N ≥ N_1`, and a vertex of a trajectory other than its root is
entered from its predecessor on the trajectory; (b) `u' := u_{N'} = u_{N'''}` lies on `g_{-N'}^σ` and `g_{-N'''}^σ`, so
on `g_{-N''}^σ` by the trapping property, which then continues through `succ_χ(u') = v`, and `g_{-N''}^σ` visits `v` once (it is a
geodesic ray, hence simple since the weights are positive on `Ω`). -/
theorem exists_entry_neighbour (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∃ k : ℕ, sideRay D G ξ σ (-(N : ℤ)) (k + 1) = v) ∧
      ∀ N' N'' N''' : ℕ, N' < N'' → N'' < N''' → ∀ k' k'' k''' : ℕ,
        sideRay D G ξ σ (-(N' : ℤ)) (k' + 1) = v → sideRay D G ξ σ (-(N'' : ℤ)) (k'' + 1) = v →
        sideRay D G ξ σ (-(N''' : ℤ)) (k''' + 1) = v →
        sideRay D G ξ σ (-(N' : ℤ)) k' = sideRay D G ξ σ (-(N''' : ℤ)) k''' →
        sideRay D G ξ σ (-(N'' : ℤ)) k'' = sideRay D G ξ σ (-(N' : ℤ)) k' := by
  exact exists_entry_neighbour_route P hΩ hu hξ σ hv

/-- **Unique predecessor.** For
`χ ∈ Σ_good^+` and `v ∈ Λ_*^σ(χ)` there is exactly one `u' ∈ Λ_*^σ(χ)` with `succ_χ(u') = v`. The argument: by
the entry-neighbour lemma the entry neighbour `u_N` takes at most four values on intervals of `N`, so it is constant `= u_*(v)` for all
large `N`, and then `u_*(v) ∈ V(g_{-N}^σ)` for all large `N`, i.e. `u_*(v) ∈ Λ_*^σ(χ)` with `succ_χ(u_*(v)) = v`; if
`u'' ∈ Λ_*^σ(χ)` has `succ_χ(u'') = v`, then for large `N` the simple path `g_{-N}^σ` contains both `u'' → v`
(`u''` lies on `g_{-N}^σ` by successor and segment closure) and `u_N → v`, forcing `u'' = u_*(v)`. -/
theorem existsUnique_pred_mem_hitSet (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    ∃! u' : Vertex, u' ∈ hitSet D G ξ σ ∧ lineSucc D G ξ σ u' = v := by
  exact existsUnique_pred_mem_hitSet_route P hΩ hu hξ σ hv

/-- **`Λ_*^σ(χ)` is a single doubly infinite trajectory.** For `χ ∈ Σ_σ` there is an injective `ℓ : ℤ → ℤ²` with `ℓ(k+1) = succ_χ(ℓ(k))` for all
`k ∈ ℤ` and `{ℓ(k) : k ∈ ℤ} = Λ_*^σ(χ)`: this is the oriented line `L_*^σ(χ)` (`ℓ_k` of the last step is `ℓ(k)` with
`ℓ(0) = w_0(χ)`). The argument: `Λ_*^σ(χ)` is nonempty, closed under `succ_χ` (successor closure), every vertex has a
unique predecessor in it and any two vertices are joined by a segment (segment closure); trajectories of
`𝒢_{u_σ(ω)}(ω)` are geodesic rays, hence simple (positive weights on `Ω`), so there are no cycles. -/
theorem exists_line_of_mem_sigmaSet (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) {ξ : CrossState D}
    (hξ : ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) :
    ∃ ℓ : ℤ → Vertex, Function.Injective ℓ ∧ (∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k)) ∧
      range ℓ = hitSet D G ξ σ := by
  exact exists_line_of_mem_sigmaSet_route P hΩ hu σ hξ

/-- **Oriented covariance of the line.** For `P_+`-almost every `χ`, every `n ∈ ℤ` and every `v ∈ Λ_*^σ(χ)`, the arrow of `L_*^σ(S^n χ)` at `v - z_n(χ)` is the arrow
of `L_*^σ(χ)` at `v`: `𝒢_{u_σ(ω_n)}(ω_n)(v - z_n(χ)) = 𝒢_{u_σ(ω)}(ω)(v)` (`ω_n` the environment of `S^n χ`), i.e.
`succ_{S^n χ}(v - z_n(χ)) = succ_χ(v) - z_n(χ)`. With the shift covariance of the vertex sets (`v - z_n(χ) ∈ Λ_*^σ(S^n χ)`) this says
`L_*^σ(S^n χ) = L_*^σ(χ) - z_n(χ)` as oriented paths; consequently the successor iterates and the signed step distance
along the two lines correspond. The argument: `(θ_z, r_z)`-covariance of the graph, `𝒢_{r_z(u)}(θ_z ω)(x) = 𝒢_u(ω)(x + z)`
(interior-graph proposition); on the line it is read off the ray covariance of the crossing-system proposition: for `v = g_m^σ(χ)(k)`
the rays `g_{m-n}^σ(S^n χ)` and `g_m^σ(χ)` are the same trajectory up to the shift `z_n(χ)`, and the arrow at a vertex of a
trajectory is the difference of its consecutive vertices. The input is `ae_crossIter_covariant`. -/
theorem lineField_crossIter (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) (σ : Bool) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℤ, ∀ v ∈ hitSet D G ξ σ,
      lineField D G σ (crossIter D n ξ) (v - zPos D ξ n) = lineField D G σ ξ v := by
  exact lineField_crossIter_route P hP hD hΩ u σ

/-- **Tightness and the bigeodesic property.** For a state `χ` with `ω ∈ Ω` and every vertex `x`, the trajectory `γ = γ_{u_σ(ω)}(x; ω)` is simple and
`b_{u_σ(ω)}`-tight: every step is a tight successor of `b_u^ω` (`b_u(γ_k, γ_{k+1}) = ω_{γ_kγ_{k+1}}`) and
`T_ω(x, γ_m) = b_u^ω(x, γ_m)` for every `m` (so every finite subpath of `γ`, hence of `L_*^σ(χ)`, is a geodesic). The
argument: `u = t^±(ω) ∈ K(ω) ∩ (0, 𝔏(ω))` and `γ` is a `b_u`-tight ray (`IsContourEvent.graph_tight`), so each
edge is a geodesic, `b_u` is additive and dominated by `T_ω` (`VariationPath`), whence `T_ω(γ) = Σ ω_e = Σ b_u(γ_k, γ_{k+1})
= b_u(x, γ_m) ≤ T_ω(x, γ_m)`; the path is simple since `ω > 0` on `Ω` (`IsMetricConfig`). -/
theorem fieldRay_tight_bigeodesic (P : Measure Config) {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (σ : Bool) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (x : Vertex) :
    (∀ k : ℕ, IsTightSuccessor ξ.ω (D.b ξ.ω (sideTime D ξ σ)) (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1))) ∧
      (∀ m : ℕ, (passageTime ξ.ω x (fieldRay G ξ.ω (sideTime D ξ σ) x m) : ℝ) = D.b ξ.ω (sideTime D ξ σ) x (fieldRay G ξ.ω (sideTime D ξ σ) x m)) ∧
      Function.Injective (fieldRay G ξ.ω (sideTime D ξ σ) x) := by
  exact fieldRay_tight_bigeodesic_route P hΩ σ hξ x

/-- **The forward rays of `L_*^σ(χ)`.**
Let `χ ∈ Σ_good^+` and `v ∈ Λ_*^σ(χ)`. Then for all large `N` the forward ray `γ_{u_σ(ω)}(v; ω)` is the tail of
`g_{-N}^σ` from `v` (`g_{-N}^σ(k + j) = γ(j)` for some `k`), it lies in `𝒪_J(v)`, and it has the end `e^σ(χ)`, i.e. it
coalesces with `g_n^σ` for every `n ∈ ℤ`. The argument: `v ∈ V(g_{-N}^σ)` for `N ≥ N_0(v)` and `g_{-N}^σ` is the
`𝒢_u(ω)`-trajectory of its root, so `γ_u(v; ω) = g_{-N}^σ[v, ∞)` (`fieldRay_add`); all `g_n^σ` coalesce (`Σ_good^+`)
and `γ_u(v)` lies in `𝒪_J(v)` (`graph_tight`). -/
theorem forward_ray_coalesce (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, ∀ j : ℕ, sideRay D G ξ σ (-(N : ℤ)) (k + j) = fieldRay G ξ.ω (sideTime D ξ σ) v j) ∧
      fieldRay G ξ.ω (sideTime D ξ σ) v ∈ gapRays Ga Gb ξ.ω v ∧ ∀ n : ℤ, Coalesce (fieldRay G ξ.ω (sideTime D ξ σ) v) (sideRay D G ξ σ n) := by
  exact forward_ray_coalesce_route P hΩ hξ σ hv

end AhlbergHoffman.A2.PartE
