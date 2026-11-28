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
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.OrbitLine
public import AhlbergHoffman.A2.PartE.Route.OrbitSides
public import AhlbergHoffman.A2.PartE.Route.PocketExitTight
public import AhlbergHoffman.A2.PartE.Route.PocketLineRays
public import AhlbergHoffman.A2.PartE.Route.RayArcs
public import AhlbergHoffman.A2.PartE.Route.Trap
public import AhlbergHoffman.A2.PartE.Route.GoodSet

/-!
# The pocket exit of `G_a(x̃_0^-)` and `P_+(Σ_- ∪ Σ_+) = 1`

Third step of the gap-emptiness theorem. The pockets are `pocketVertices` (`W_m`) and `outerVertices` (`U_m`) of the curve `pocketLine` (`Λ_m`).

* `ae_mem_closedPocket_of_lt_route`: for `m < n` the corners of the crossed edge `ẽ_n` are not on
  the left of `Λ_m` (`orbit_sides_route`), and every vertex off the line `Λ_m` is on its left or on its
  right.
* `ae_finite_range_Ga_inter_pocketLine_route_of_good`, `ae_eventually_mem_outerVertices_Ga_route_of_good`
  and `ae_exists_mem_Ga_inter_sideRay_route_of_good`: the end order of `Σ_good^+`
  (`end(G_a) ≺ e^+ ≺ e^- ≺ end(G_b)`, `ae_mem_goodSet`) is an
  explicit hypothesis `hgood : ∀ᵐ ξ ∂P_+, ξ ∈ Σ_good^+`. The cyclic order `(g_m^+, g_m^-, G_a(x̃_0^-))` follows from
  it (`rayArcs_ccw_of_endsLT_endsLT`, and the coalescence of the left and of the right rays); the ray `G_a(x̃_0^-)`
  then coalesces with neither `g_m^±` (finite intersections), its tail is on the left of `Λ_m`, and a
  lattice path from `x̃_0^-` on the right of `Λ_m` to a left vertex meets `Λ_m` (Jordan separation of the
  pocket line of two rays, `not_isLeftOf_and_isRightOf_pocketLineOfRays`: no column finiteness is needed).
* `plusMeasure_compl_sigmaSet_union_route_of_good_of_recurrent_bound`: `hgood` and the recurrent bound
  (`ae_recurrent_bound`) are explicit hypotheses. The pocket exit, the
  tightness bound and the pigeonhole give a vertex `z_*` on `g_{-N}^σ` for infinitely many `N`; it lies
  in `Λ_*^σ` (stabilization of the hit set, proved here as `pocketExit_mem_hitSet_of_frequently`), so `χ ∈ Σ_σ`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Common

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- `P_+`-almost every state is a crossing state. -/
private theorem pocketExit_ae_mem_crossSet [IsProbabilityMeasure P] (hD : IsVarParam P Ga Gb D)
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ crossSet D Ω := by
  have hA : MeasurableSet (plusSet D Ω u) := (measurableSet_crossSet_plusSet_route hD hΩ u).2.1
  have h : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ plusSet D Ω u :=
    ProbabilityTheory.ae_cond_mem (μ := crossMeasure P D Ω) hA
  filter_upwards [h] with ξ hξ
  exact hξ.1

/-- The cyclic order `(g_m^+, g_m^-, G_a(x̃_0^-))` on `Σ_good^+`: `end(G_a) ≺ e^+ ≺ e^-` in the order cut at
`end(G_{-a})`, the right rays coalesce with each other, the left rays too, and `G_a` is a coalescing family. -/
private theorem pocketExit_ccw (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} {u : Plane}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (m : ℤ) :
    EndsCCW (rightRay D G ξ m) (leftRay D G ξ m) (Ga ξ.ω (xMinus D ξ 0)) := by
  obtain ⟨-, hω, -, hLc, hRc, -, -, hGaR, hRL, -⟩ := hξ
  have h0 : EndsCCW (rightRay D G ξ 0) (leftRay D G ξ 0) (Ga ξ.ω 0) :=
    (rayArcs_ccw_of_endsLT_endsLT hGaR hRL).rotate
  have hfam := (hΩ.families ξ.ω hω).2.1
  exact flowOrd_third (hfam.2.1 0 (xMinus D ξ 0))
    (flowOrd_second (hLc 0 m) (flowOrd_first (hRc 0 m) h0))

/-- `G_a(x̃_0^-)` is a geodesic ray from its own initial vertex. -/
private theorem pocketExit_mem_rays (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω)
    (x : Vertex) : Ga ω x ∈ rays ω (Ga ω x 0) :=
  rayArcs_mem_rays_self ((hΩ.families ω hω).2.1.1 x)

/-- No vertex lies on both sides of the pocket line. -/
private theorem pocketExit_not_both (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) (z : Vertex) :
    ¬ (Planar.IsLeftOf (pocketLine D G ξ m) z ∧ Planar.IsRightOf (pocketLine D G ξ m) z) := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  have hdisj : Disjoint (Set.range (rightRay D G ξ m)) (Set.range (leftRay D G ξ m)) :=
    ((sideRay_disjoint_pocketLine_isLine_route hΩ hξ.2.1 hξ.2.2).1 m m).symm
  have hadj : Planar.squareLattice.Adj (rightRay D G ξ m 0) (leftRay D G ξ m 0) := by
    simpa [leftRay, rightRay, fieldRay_zero, xMinus, xPlus] using
      (Separation.adj_corner (crossAt D ξ m).q (crossAt D ξ m).i).symm
  rw [pocketLine_eq_pocketLineOfRays_of_ne D G ξ m
      (rightRay_one_ne_leftRay_zero_of_disjoint D G ξ m hdisj),
    isLeftOf_comp_add_iff, isRightOf_comp_add_iff]
  exact not_isLeftOf_and_isRightOf_pocketLineOfRays hgp hgm hadj hdisj z

end Common

/-! ### The later crossed edges lie in the closed pocket -/

/-- For `P_+`-almost every `χ` and all `m < n`, both endpoints
of the `n`-th crossed edge lie in `W_m ∪ V(Λ_m)` (`ae_mem_closedPocket_of_lt`). -/
theorem ae_mem_closedPocket_of_lt_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane} :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m n : ℤ, m < n →
      xMinus D ξ n ∈ pocketVertices D G ξ m ∪ range (pocketLine D G ξ m) ∧
        xPlus D ξ n ∈ pocketVertices D G ξ m ∪ range (pocketLine D G ξ m) := by
  filter_upwards [pocketExit_ae_mem_crossSet hD hΩ u] with ξ hξ
  intro m n hmn
  have hline : Planar.IsLine Planar.squareLattice (pocketLine D G ξ m) :=
    ((sideRay_disjoint_pocketLine_isLine_route hΩ hξ.2.1 hξ.2.2).2.2 m).1
  have hsides := (orbit_sides_route hΩ hξ m n).1 hmn
  have key : ∀ z : Vertex, ¬ Planar.IsLeftOf (pocketLine D G ξ m) z →
      z ∈ pocketVertices D G ξ m ∪ range (pocketLine D G ξ m) := by
    intro z hz
    by_cases hzr : z ∈ range (pocketLine D G ξ m)
    · exact Or.inr hzr
    · rcases Planar.isLeftOf_or_isRightOf hline hzr with h | h
      · exact absurd h hz
      · exact Or.inl h
  exact ⟨key _ hsides.1, key _ hsides.2⟩

/-! ### The tail of `G_a(x̃_0^-)` -/

/-- `ae_finite_range_Ga_inter_pocketLine`, with the almost sure end order of `Σ_good^+` (`ae_mem_goodSet`) as the hypothesis `hgood`. -/
theorem ae_finite_range_Ga_inter_pocketLine_route_of_good (P : Measure Config)
    [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane}
    (hgood : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ,
      (range (Ga ξ.ω (xMinus D ξ 0)) ∩ range (pocketLine D G ξ m)).Finite := by
  filter_upwards [pocketExit_ae_mem_crossSet hD hΩ u, hgood] with ξ hξ hg m
  have hω : ξ.ω ∈ Ω := hξ.2.1
  have hccw := pocketExit_ccw hΩ hg m
  have hmet := hΩ.metric ξ.ω hω
  have hc := pocketExit_mem_rays hΩ hω (xMinus D ξ 0)
  have hR : rightRay D G ξ m ∈ rays ξ.ω (rightRay D G ξ m 0) :=
    rayArcs_mem_rays_self (orbitLine_rightRay_mem_rays hΩ hω hξ.2.2 m)
  have hL : leftRay D G ξ m ∈ rays ξ.ω (leftRay D G ξ m 0) :=
    rayArcs_mem_rays_self (orbitLine_leftRay_mem_rays hΩ hω hξ.2.2 m)
  have h₁ : ¬ Coalesce (Ga ξ.ω (xMinus D ξ 0)) (rightRay D G ξ m) := fun h =>
    PartB.B10.not_coalesce_outer hccw (PartA.coalesce_symmetric h)
  have h₂ : ¬ Coalesce (Ga ξ.ω (xMinus D ξ 0)) (leftRay D G ξ m) := fun h =>
    PartB.B10.not_coalesce_right hccw (PartA.coalesce_symmetric h)
  have hf1 := PartA.finite_range_inter_of_not_coalesce hmet hc hR h₁
  have hf2 := PartA.finite_range_inter_of_not_coalesce hmet hc hL h₂
  refine (hf1.union hf2).subset ?_
  rintro z ⟨hzc, hzp⟩
  rcases orbitLine_range_pocketLine_subset ξ m hzp with h | h
  · exact Or.inl ⟨hzc, h⟩
  · exact Or.inr ⟨hzc, h⟩

/-- `ae_eventually_mem_outerVertices_Ga`, with the almost sure end order of `Σ_good^+` (`ae_mem_goodSet`) as the hypothesis `hgood`. -/
theorem ae_eventually_mem_outerVertices_Ga_route_of_good (P : Measure Config)
    [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane}
    (hgood : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ, ∀ᶠ k : ℕ in atTop,
      Ga ξ.ω (xMinus D ξ 0) k ∈ outerVertices D G ξ m := by
  filter_upwards [pocketExit_ae_mem_crossSet hD hΩ u, hgood] with ξ hξ hg m
  have hccw := pocketExit_ccw hΩ hg m
  have hc := pocketExit_mem_rays hΩ hξ.2.1 (xMinus D ξ 0)
  have h₁ : ¬ Coalesce (Ga ξ.ω (xMinus D ξ 0)) (rightRay D G ξ m) := fun h =>
    PartB.B10.not_coalesce_outer hccw (PartA.coalesce_symmetric h)
  have h₂ : ¬ Coalesce (Ga ξ.ω (xMinus D ξ 0)) (leftRay D G ξ m) := fun h =>
    PartB.B10.not_coalesce_right hccw (PartA.coalesce_symmetric h)
  exact ((eventually_isLeftOf_pocketLine_iff_route hΩ hξ m hc h₁ h₂).2 hccw).mono fun k hk => hk

/-! ### The pocket exit -/

/-- `ae_exists_mem_Ga_inter_sideRay`, with the almost sure end order of `Σ_good^+` (`ae_mem_goodSet`) as the hypothesis `hgood`. -/
theorem ae_exists_mem_Ga_inter_sideRay_route_of_good (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane}
    (hgood : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ, 1 ≤ N →
      ∃ σ : Bool, ∃ w ∈ range (Ga ξ.ω (xMinus D ξ 0)), w ∈ range (sideRay D G ξ σ (-(N : ℤ))) := by
  filter_upwards [pocketExit_ae_mem_crossSet hD hΩ u,
    ae_eventually_mem_outerVertices_Ga_route_of_good P hD hΩ hgood,
    ae_mem_closedPocket_of_lt_route P hD hΩ] with ξ hξ hout hpk N hN
  have hω : ξ.ω ∈ Ω := hξ.2.1
  have hfam := (hΩ.families ξ.ω hω).2.1
  have hc : Ga ξ.ω (xMinus D ξ 0) ∈ rays ξ.ω (xMinus D ξ 0) := hfam.1 _
  have hc0 : Ga ξ.ω (xMinus D ξ 0) 0 = xMinus D ξ 0 := hc.1
  set c : Ray := Ga ξ.ω (xMinus D ξ 0) with hcdef
  have hmN : -(N : ℤ) < 0 := by omega
  have hx0 := (hpk (-(N : ℤ)) 0 hmN).1
  -- the ray `c` meets one of the two rays of `Λ_{-N}`
  have hmeet : ∃ n : ℕ, c n ∈ range (rightRay D G ξ (-(N : ℤ))) ∪ range (leftRay D G ξ (-(N : ℤ))) := by
    by_contra hcon
    push Not at hcon
    have hoff : ∀ n : ℕ, c n ∉ range (pocketLine D G ξ (-(N : ℤ))) := fun n hn =>
      hcon n (orbitLine_range_pocketLine_subset ξ _ hn)
    rcases hx0 with hx0 | hx0
    · have hpos : ∀ e : Edge, 0 < ξ.ω e := (hΩ.metric ξ.ω hω).1
      have hcR := AhlbergHoffman.Glue.isRay_planar hpos hc.2
      have hright : ∀ j : ℕ, Planar.IsRightOf (pocketLine D G ξ (-(N : ℤ))) (c j) := by
        intro j
        have h0 : Planar.IsRightOf (pocketLine D G ξ (-(N : ℤ))) (c 0) := by
          rw [hc0]
          exact hx0
        exact (Planar.isRightOf_iff_of_seq hcR.adj (Nat.zero_le j) fun k _ _ => hoff k).1 h0
      obtain ⟨j, hj⟩ := (hout (-(N : ℤ))).exists
      exact pocketExit_not_both hΩ hξ (-(N : ℤ)) (c j) ⟨hj, hright j⟩
    · have h0 : c 0 ∈ range (pocketLine D G ξ (-(N : ℤ))) := by
        rw [hc0]
        exact hx0
      exact hoff 0 h0
  obtain ⟨n, hn | hn⟩ := hmeet
  · exact ⟨true, c n, ⟨n, rfl⟩, by simpa [sideRay_true] using hn⟩
  · exact ⟨false, c n, ⟨n, rfl⟩, by simpa [sideRay_false] using hn⟩

/-! ### The three statements above, with the end order taken from `Route.GoodSet` -/

/-- The same statement as above, with the end order of `Σ_good^+` given by `ae_mem_goodSet_route`. -/
theorem ae_finite_range_Ga_inter_pocketLine_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ,
      (range (Ga ξ.ω (xMinus D ξ 0)) ∩ range (pocketLine D G ξ m)).Finite :=
  ae_finite_range_Ga_inter_pocketLine_route_of_good P hD hΩ
    (ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)

/-- The same statement as above, with the end order of `Σ_good^+` given by `ae_mem_goodSet_route`. -/
theorem ae_eventually_mem_outerVertices_Ga_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ, ∀ᶠ k : ℕ in atTop,
      Ga ξ.ω (xMinus D ξ 0) k ∈ outerVertices D G ξ m :=
  ae_eventually_mem_outerVertices_Ga_route_of_good P hD hΩ
    (ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)

/-- The same statement as above, with the end order of `Σ_good^+` given by `ae_mem_goodSet_route`. -/
theorem ae_exists_mem_Ga_inter_sideRay_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ, 1 ≤ N →
      ∃ σ : Bool, ∃ w ∈ range (Ga ξ.ω (xMinus D ξ 0)), w ∈ range (sideRay D G ξ σ (-(N : ℤ))) :=
  ae_exists_mem_Ga_inter_sideRay_route_of_good P hD hΩ
    (ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu)

/-! ### The contour-bigeodesic lemma, second part: a vertex on infinitely many `g_{-N}^σ` is in the hit set -/

section HitSet

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- A vertex on `g_{m₁}^σ` and on `g_{m₂}^σ` lies on `g_n^σ` for `m₁ < n < m₂`: the first common vertex of the two
rays lies on `g_n^σ` (first-common-vertex form of trapping), and the three rays are trajectories of the one arrow field `𝒢_{u_σ(ω)}(ω)`. -/
private theorem pocketExit_mem_sideRay_between (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂) {z : Vertex}
    (hz₁ : z ∈ range (sideRay D G ξ σ m₁)) (hz₂ : z ∈ range (sideRay D G ξ σ m₂)) :
    z ∈ range (sideRay D G ξ σ n) := by
  classical
  obtain ⟨iz, hiz⟩ := hz₁
  obtain ⟨jz, hjz⟩ := hz₂
  have hex : ∃ i : ℕ, ∃ j : ℕ, sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j :=
    ⟨iz, jz, by rw [hiz, hjz]⟩
  obtain ⟨j, hij⟩ := Nat.find_spec hex
  have hfirst : ∀ i' < Nat.find hex, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j' :=
    fun i' hi' j' h => Nat.find_min hex hi' ⟨j', h⟩
  have hle : Nat.find hex ≤ iz := Nat.find_min' hex ⟨jz, by rw [hiz, hjz]⟩
  obtain ⟨l, hl⟩ := mem_range_sideRay_of_firstCommon_route hΩ hξ σ h₁ h₂ hij hfirst
  obtain ⟨x₁, hx₁⟩ := pocketTight_sideRay_eq (D := D) (G := G) ξ σ m₁
  obtain ⟨xn, hxn⟩ := pocketTight_sideRay_eq (D := D) (G := G) ξ σ n
  have key : ∀ i l : ℕ, i ≤ iz → sideRay D G ξ σ n l = sideRay D G ξ σ m₁ i →
      sideRay D G ξ σ n (l + (iz - i)) = sideRay D G ξ σ m₁ iz := by
    intro i l hi hl
    rw [hxn, hx₁] at hl ⊢
    calc fieldRay G ξ.ω (sideTime D ξ σ) xn (l + (iz - i))
        = fieldRay G ξ.ω (sideTime D ξ σ) (fieldRay G ξ.ω (sideTime D ξ σ) xn l) (iz - i) :=
          (fieldRay_add G ξ.ω (sideTime D ξ σ) xn l (iz - i)).symm
      _ = fieldRay G ξ.ω (sideTime D ξ σ) (fieldRay G ξ.ω (sideTime D ξ σ) x₁ i) (iz - i) := by
          rw [hl]
      _ = fieldRay G ξ.ω (sideTime D ξ σ) x₁ (i + (iz - i)) := fieldRay_add G ξ.ω (sideTime D ξ σ) x₁ i (iz - i)
      _ = fieldRay G ξ.ω (sideTime D ξ σ) x₁ iz := by
          congr 1
          omega
  exact ⟨l + (iz - Nat.find hex), by rw [key _ l hle hl, hiz]⟩

/-- **Stabilization of the hit set** (`mem_hitSet_of_frequently`) for a crossing state: a vertex lying on `g_{-N}^σ` for
infinitely many `N` lies in `Λ_*^σ(χ)`. -/
private theorem pocketExit_mem_hitSet_of_frequently (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {z : Vertex}
    (hz : ∃ᶠ N : ℕ in atTop, z ∈ range (sideRay D G ξ σ (-(N : ℤ)))) : z ∈ hitSet D G ξ σ := by
  rw [mem_hitSet]
  obtain ⟨N₁, hN₁, hzN₁⟩ := Filter.frequently_atTop.1 hz 1
  refine ⟨N₁, hN₁, fun N hN => ?_⟩
  rcases hN.eq_or_lt with h | h
  · rw [← h]
    exact hzN₁
  · obtain ⟨N₂, hN₂, hzN₂⟩ := Filter.frequently_atTop.1 hz (N + 1)
    exact pocketExit_mem_sideRay_between hΩ hξ σ (m₁ := -(N₂ : ℤ)) (n := -(N : ℤ)) (m₂ := -(N₁ : ℤ))
      (by omega) (by omega) hzN₂ hzN₁

end HitSet

/-! ### `P_+(Σ_- ∪ Σ_+) = 1` -/

/-- `P_+(Σ_- ∪ Σ_+) = 1` (`plusMeasure_compl_sigmaSet_union`), with the almost sure end order of `Σ_good^+` (`ae_mem_goodSet`) as the hypothesis `hgood` and the recurrent bound (`ae_recurrent_bound`) as the
hypothesis `hrec`. -/
theorem plusMeasure_compl_sigmaSet_union_route_of_good_of_recurrent_bound (P : Measure Config)
    [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane}
    (hgood : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u)
    (hrec : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M₀ : ℝ, ∃ᶠ N : ℕ in atTop,
      |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ M₀ ∧
        |D.b ξ.ω 0 (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ)))| ≤ M₀) :
    plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u false ∪ sigmaSet D G Gm Ga Gb Ω u true)ᶜ = 0 := by
  have hexit :=
    ae_exists_mem_Ga_inter_sideRay_route_of_good P hD hΩ hgood
  have hae : ∀ᵐ ξ ∂(plusMeasure P D Ω u),
      ξ ∈ sigmaSet D G Gm Ga Gb Ω u false ∪ sigmaSet D G Gm Ga Gb Ω u true := by
    filter_upwards [pocketExit_ae_mem_crossSet hD hΩ u, hgood, hrec, hexit] with ξ hξ hg hr hex
    obtain ⟨M₀, hM⟩ := hr
    have hS := Nat.frequently_atTop_iff_infinite.1 (hM.and_eventually (eventually_ge_atTop 1))
    obtain ⟨σ, z, hz⟩ := exists_frequently_mem_sideRay_route P hΩ hξ.2.1 M₀ _ hS
      (fun N hN => by
        obtain ⟨⟨hb1, hb2⟩, hN1⟩ := hN
        obtain ⟨σ, w, hwG, hwS⟩ := hex N hN1
        refine ⟨σ, w, hwG, hwS, ?_⟩
        cases σ
        · exact sub_le_of_mem_range_sideRay_route P hΩ hξ.2.1 false N hb1 hwS
        · exact sub_le_of_mem_range_sideRay_route P hΩ hξ.2.1 true N hb2 hwS)
    have hz' := pocketExit_mem_hitSet_of_frequently hΩ hξ σ hz
    cases σ
    · exact Or.inl ⟨hg, z, hz'⟩
    · exact Or.inr ⟨hg, z, hz'⟩
  exact ae_iff.1 hae

end AhlbergHoffman.A2.PartE
