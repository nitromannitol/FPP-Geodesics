/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Route.CrossIterCov
public import AhlbergHoffman.A2.PartE.Route.LineCore

/-!
# Covariance of the hit set and of the line field

The ray covariance `g_m^σ(S^j χ) = g_{m+j}^σ(χ) - z_j(χ)` of `ae_crossIter_covariant_route` holds
`M`-almost surely, hence `P_+`-almost surely (`P_+ = M(· | Σ_cross^+) ≪ M`).

* `hitCov_eventually_nat_sub_iff`: shifting the index of an eventual statement in `ℕ` by an integer `n`;
* `hitSet_crossIter_of_cov`: the ray covariance for one `j` gives `Λ_*^σ(S^j χ) = Λ_*^σ(χ) - z_j(χ)` (the shift
  `N ↦ N - j` of the index in the liminf defining `Λ_*^σ`);
* `lineSucc_crossIter_of_cov`, `lineField_crossIter_of_cov`: the ray covariance at the indices `(-N₀ - n, k)`,
  `(-N₀ - n, k + 1)` of a vertex `v = g_{-N₀}^σ(χ)(k)` of the hit set gives
  `succ_{S^n χ}(v - z_n(χ)) = succ_χ(v) - z_n(χ)`, i.e. the covariance of the arrow of the line;
* `hitSet_crossIter_route` and `lineField_crossIter_route`: the two resulting statements.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- Shifting the index of an eventual statement along `ℕ` by an integer `n` does not change it. -/
theorem hitCov_eventually_nat_sub_iff (Q : ℤ → Prop) (n : ℤ) :
    (∀ᶠ N : ℕ in atTop, Q ((N : ℤ) - n)) ↔ (∀ᶠ N : ℕ in atTop, Q (N : ℤ)) := by
  have key : ∀ (c : ℤ), (∀ᶠ N : ℕ in atTop, Q ((N : ℤ) - c)) ↔ ∃ M : ℤ, ∀ m : ℤ, M ≤ m → Q m := by
    intro c
    rw [Filter.eventually_atTop]
    constructor
    · rintro ⟨N₀, hN⟩
      refine ⟨(N₀ : ℤ) - c, fun m hm => ?_⟩
      have := hN (m + c).toNat (by omega)
      have e : (((m + c).toNat : ℕ) : ℤ) - c = m := by omega
      rwa [e] at this
    · rintro ⟨M, hM⟩
      exact ⟨(M + c).toNat, fun N hN => hM _ (by omega)⟩
  rw [key n]
  have := key 0
  simp only [sub_zero] at this
  rw [this]

/-- Deterministic core: the ray covariance for one `j` gives `Λ_*^σ(S^j χ) = Λ_*^σ(χ) - z_j(χ)`. -/
theorem hitSet_crossIter_of_cov {D : VarData} {G : ContourField} (ξ : CrossState D) (σ : Bool) (j : ℤ)
    (hcov : ∀ (n : ℤ) (k : ℕ),
      sideRay D G (crossIter D j ξ) σ n k = sideRay D G ξ σ (n + j) k - zPos D ξ j) :
    hitSet D G (crossIter D j ξ) σ = (fun v => v - zPos D ξ j) '' hitSet D G ξ σ := by
  ext v
  have h1 : v ∈ hitSet D G (crossIter D j ξ) σ ↔
      ∀ᶠ N : ℕ in atTop, v + zPos D ξ j ∈ Set.range (sideRay D G ξ σ (-((N : ℤ) - j))) := by
    rw [mem_hitSet]
    have hr : ∀ N : ℕ, v ∈ Set.range (sideRay D G (crossIter D j ξ) σ (-(N : ℤ))) ↔
        v + zPos D ξ j ∈ Set.range (sideRay D G ξ σ (-((N : ℤ) - j))) := by
      intro N
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        rw [hcov, show -(N : ℤ) + j = -((N : ℤ) - j) by ring]; abel
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hcov, show -(N : ℤ) + j = -((N : ℤ) - j) by ring, hk]; abel
    simp only [hr]
    constructor
    · rintro ⟨N₀, -, h⟩
      exact Filter.eventually_atTop.2 ⟨N₀, h⟩
    · intro h
      obtain ⟨N₀, h⟩ := Filter.eventually_atTop.1 h
      exact ⟨max N₀ 1, le_max_right _ _, fun N hN => h N ((le_max_left _ _).trans hN)⟩
  have h2 : v + zPos D ξ j ∈ hitSet D G ξ σ ↔
      ∀ᶠ N : ℕ in atTop, v + zPos D ξ j ∈ Set.range (sideRay D G ξ σ (-(N : ℤ))) := by
    rw [mem_hitSet, Filter.eventually_atTop]
    constructor
    · rintro ⟨N₀, -, h⟩; exact ⟨N₀, h⟩
    · rintro ⟨N₀, h⟩
      exact ⟨max N₀ 1, le_max_right _ _, fun N hN => h N ((le_max_left _ _).trans hN)⟩
  rw [h1, mem_image]
  constructor
  · intro h
    refine ⟨v + zPos D ξ j, h2.2 ((hitCov_eventually_nat_sub_iff
      (fun m : ℤ => v + zPos D ξ j ∈ Set.range (sideRay D G ξ σ (-m))) j).1 h), by simp⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' := h2.1 (by simpa using hw)
    exact (hitCov_eventually_nat_sub_iff
      (fun m : ℤ => w - zPos D ξ j + zPos D ξ j ∈ Set.range (sideRay D G ξ σ (-m))) j).2
        (by simpa using hw')

/-- Deterministic core: the ray covariance for one `n` gives the covariance of the successor along the line,
`succ_{S^n χ}(v - z_n(χ)) = succ_χ(v) - z_n(χ)`, at every vertex `v` of the hit set. -/
theorem lineSucc_crossIter_of_cov {D : VarData} {G : ContourField} (ξ : CrossState D) (σ : Bool) (n : ℤ)
    (hcov : ∀ (m : ℤ) (k : ℕ),
      sideRay D G (crossIter D n ξ) σ m k = sideRay D G ξ σ (m + n) k - zPos D ξ n)
    {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    lineSucc D G (crossIter D n ξ) σ (v - zPos D ξ n) = lineSucc D G ξ σ v - zPos D ξ n := by
  obtain ⟨N₀, -, hN⟩ := mem_hitSet.1 hv
  obtain ⟨k, hk⟩ := hN N₀ le_rfl
  have e1 : sideRay D G (crossIter D n ξ) σ (-(N₀ : ℤ) - n) k = v - zPos D ξ n := by
    rw [hcov, show -(N₀ : ℤ) - n + n = -(N₀ : ℤ) by ring, hk]
  have e2 : sideRay D G (crossIter D n ξ) σ (-(N₀ : ℤ) - n) (k + 1) =
      lineSucc D G ξ σ v - zPos D ξ n := by
    rw [hcov, show -(N₀ : ℤ) - n + n = -(N₀ : ℤ) by ring, sideRay_succ, hk]
  rw [← e2, sideRay_succ, e1]

/-- Deterministic core: the ray covariance for one `n` gives the covariance of the arrows of the line. -/
theorem lineField_crossIter_of_cov {D : VarData} {G : ContourField} (ξ : CrossState D) (σ : Bool) (n : ℤ)
    (hcov : ∀ (m : ℤ) (k : ℕ),
      sideRay D G (crossIter D n ξ) σ m k = sideRay D G ξ σ (m + n) k - zPos D ξ n)
    {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    lineField D G σ (crossIter D n ξ) (v - zPos D ξ n) = lineField D G σ ξ v := by
  have h1 := lineSucc_eq_add_lineField D G σ (crossIter D n ξ) (v - zPos D ξ n)
  have h2 := lineSucc_eq_add_lineField D G σ ξ v
  rw [lineSucc_crossIter_of_cov ξ σ n hcov hv, h2] at h1
  linear_combination -h1

/-- The ray covariance (`ae_crossIter_covariant_route`) holds `P_+`-almost surely (`P_+ = M(· | Σ_cross^+) ≪ M`). -/
theorem hitCov_ae_sideRay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ (σ : Bool) (j m : ℤ) (k : ℕ),
      sideRay D G (crossIter D j ξ) σ m k = sideRay D G ξ σ (m + j) k - zPos D ξ j := by
  have hAC : plusMeasure P D Ω u ≪ crossMeasure P D Ω := ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [hAC.ae_le (ae_crossIter_covariant_route P hP hD hΩ)] with ξ h σ j m k
  exact (h j).2 m |>.2.2.2 σ k

theorem hitSet_crossIter_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (u : Plane) (σ : Bool) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℤ,
      hitSet D G (crossIter D n ξ) σ = (fun v => v - zPos D ξ n) '' hitSet D G ξ σ := by
  filter_upwards [hitCov_ae_sideRay P hP hD hΩ u] with ξ h n
  exact hitSet_crossIter_of_cov ξ σ n (h σ n)

theorem lineField_crossIter_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (u : Plane) (σ : Bool) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℤ, ∀ v ∈ hitSet D G ξ σ,
      lineField D G σ (crossIter D n ξ) (v - zPos D ξ n) = lineField D G σ ξ v := by
  filter_upwards [hitCov_ae_sideRay P hP hD hΩ u] with ξ h n v hv
  exact lineField_crossIter_of_cov ξ σ n (h σ n) hv

end AhlbergHoffman.A2.PartE
