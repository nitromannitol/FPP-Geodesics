/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.Trajectory
public import AhlbergHoffman.A2.PartE.Infra.TrajectoryLine
public import AhlbergHoffman.A2.PartE.Infra.SignedDist
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.HitLine
public import AhlbergHoffman.A2.PartE.Route.EndsOrder

/-!
# Entry neighbours, the unique predecessor, the line and the full statement

Facts for the contour-bigeodesic lemma.

The rays `g_n^σ`, the hit set `Λ_*^σ` and the successor `succ_χ` are trajectories of the one map `lineSucc`
(`Route/LineCore.lean`), so the generic theory of `Infra/Trajectory.lean` applies once its four inputs are
supplied on `Σ_good^+`: trapping (through `hitLine_isTrapping_of_firstCommon`), injectivity of every
trajectory (the third conjunct of the tight-trajectory lemma), finite fibres of the successor (`finite_lineSucc_preimage`) and escape of
the roots, `x̃_{-N}^σ ≠ v` for large `N` (`hitUnique_eventually_sideStart_ne`: the velocity `-c u` is nonzero).

* `exists_entry_neighbour_route`: a hit vertex is entered from a neighbour by `g_{-N}^σ` for all large `N`,
  and the entry neighbour is convex in `N` (convexity of the vertex sets and injectivity).
* `existsUnique_pred_mem_hitSet_route`: a hit vertex has exactly one predecessor in the hit set.
* `exists_line_of_mem_sigmaSet_route`: on `Σ_σ` the hit set is one injective oriented line.
* `lem_contour_bigeo_iii_route`: the full statement, assembled from the previous item, the tight-trajectory lemma (at the vertices of the
  line, with `fieldRay (ℓ k) j = ℓ (k + j)`) and the forward-ray lemma.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Inputs

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- On `Σ_good^+` the roots `x̃_{-N}^σ` leave every vertex: `N⁻¹ x̃_{-N}^σ → -c u` with `c > 0`, `‖u‖ = 1`. -/
theorem hitUnique_eventually_sideStart_ne {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : IsGapDirection μ a b u) {ξ : CrossState D} (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool)
    (v : Vertex) : ∀ᶠ N : ℕ in atTop, sideStart D ξ σ (-(N : ℤ)) ≠ v := by
  obtain ⟨c, hc, -, hm, -, hp⟩ := hξ.2.2.1
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [endsOrder_gapDirection_norm hu]; exact one_ne_zero)
  have hw : -(c • u) ≠ 0 := neg_ne_zero.2 (smul_ne_zero hc.ne' hu0)
  cases σ
  · simpa [sideStart] using eventually_ne_of_tendsto_smul hw hm v
  · simpa [sideStart] using eventually_ne_of_tendsto_smul hw hp v

/-- Every trajectory `g_n^σ` is injective (the third conjunct of the tight-trajectory lemma, at the root `x̃_n^σ`). -/
theorem hitUnique_injective_sideRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (σ : Bool)
    {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (n : ℤ) :
    Function.Injective fun k : ℕ => sideRay D G ξ σ n k := by
  have h := (fieldRay_tight_bigeodesic_route P hΩ σ hξ (sideStart D ξ σ n)).2.2
  rw [← sideRay_eq_fieldRay] at h
  exact h

/-- The trapping property of `lineSucc` at the roots `x̃_n^σ`, from the first-common-vertex form of trapping. -/
theorem hitUnique_isTrapping (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) :
    IsTrapping (lineSucc D G ξ σ) (sideStart D ξ σ) :=
  hitLine_isTrapping_of_firstCommon ξ σ fun hm₁ hm₂ _ _ hij hfirst =>
    mem_range_sideRay_of_firstCommon_route hΩ hξ σ hm₁ hm₂ hij hfirst

end Inputs

section Cores

variable {D : VarData} {G : ContourField}

/-- Deterministic core of the unique predecessor: the unique predecessor from the generic trajectory theorem. -/
theorem hitUnique_existsUnique_pred_of {ξ : CrossState D} {σ : Bool}
    (htrap : IsTrapping (lineSucc D G ξ σ) (sideStart D ξ σ))
    (hinj : ∀ n : ℤ, Function.Injective fun k : ℕ => sideRay D G ξ σ n k)
    (hfin : ∀ v, {u | lineSucc D G ξ σ u = v}.Finite)
    (hesc : ∀ v, ∀ᶠ N : ℕ in atTop, sideStart D ξ σ (-(N : ℤ)) ≠ v)
    {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    ∃! u' : Vertex, u' ∈ hitSet D G ξ σ ∧ lineSucc D G ξ σ u' = v := by
  rw [hitSet_eq_liminfTrajSet] at hv ⊢
  exact existsUnique_pred_mem_liminfTrajSet
    (fun n => by simpa only [sideRay_eq_iterate] using hinj n) htrap hfin hesc hv

/-- Deterministic core: a nonempty hit set is one injective oriented line. -/
theorem hitUnique_exists_line_of_nonempty {ξ : CrossState D} {σ : Bool}
    (htrap : IsTrapping (lineSucc D G ξ σ) (sideStart D ξ σ))
    (hinj : ∀ n : ℤ, Function.Injective fun k : ℕ => sideRay D G ξ σ n k)
    (hfin : ∀ v, {u | lineSucc D G ξ σ u = v}.Finite)
    (hesc : ∀ v, ∀ᶠ N : ℕ in atTop, sideStart D ξ σ (-(N : ℤ)) ≠ v)
    (hne : (hitSet D G ξ σ).Nonempty) :
    ∃ ℓ : ℤ → Vertex, Function.Injective ℓ ∧ (∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k)) ∧
      Set.range ℓ = hitSet D G ξ σ := by
  rw [hitSet_eq_liminfTrajSet] at hne ⊢
  obtain ⟨ℓ, hi, hr, hs⟩ := exists_biInfinite_liminfTrajSet
    (fun n => by simpa only [sideRay_eq_iterate] using hinj n) htrap hfin hesc hne
  exact ⟨ℓ, hi, fun k => (hs k).symm, hr⟩

/-- Deterministic core: the entry neighbour of a hit vertex. -/
theorem hitUnique_entry_neighbour_of {ξ : CrossState D} {σ : Bool}
    (hconv : ∀ {m₁ n m₂ : ℤ}, m₁ < n → n < m₂ → ∀ {z : Vertex},
      z ∈ Set.range (sideRay D G ξ σ m₁) → z ∈ Set.range (sideRay D G ξ σ m₂) →
        z ∈ Set.range (sideRay D G ξ σ n))
    (hinj : ∀ n : ℤ, Function.Injective fun k : ℕ => sideRay D G ξ σ n k)
    (hesc : ∀ v, ∀ᶠ N : ℕ in atTop, sideStart D ξ σ (-(N : ℤ)) ≠ v)
    {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∃ k : ℕ, sideRay D G ξ σ (-(N : ℤ)) (k + 1) = v) ∧
      ∀ N' N'' N''' : ℕ, N' < N'' → N'' < N''' → ∀ k' k'' k''' : ℕ,
        sideRay D G ξ σ (-(N' : ℤ)) (k' + 1) = v → sideRay D G ξ σ (-(N'' : ℤ)) (k'' + 1) = v →
        sideRay D G ξ σ (-(N''' : ℤ)) (k''' + 1) = v →
        sideRay D G ξ σ (-(N' : ℤ)) k' = sideRay D G ξ σ (-(N''' : ℤ)) k''' →
        sideRay D G ξ σ (-(N'' : ℤ)) k'' = sideRay D G ξ σ (-(N' : ℤ)) k' := by
  constructor
  · have h1 : ∀ᶠ N : ℕ in atTop, v ∈ Set.range (sideRay D G ξ σ (-(N : ℤ))) := by
      have := hv
      rw [hitSet_eq_liminfTrajSet] at this
      simpa only [range_sideRay_eq_trajSet] using mem_liminfTrajSet_iff.1 this
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h1.and (hesc v))
    refine ⟨N₁, fun N hN => ?_⟩
    obtain ⟨⟨k, hk⟩, hne⟩ := hN₁ N hN
    cases k with
    | zero =>
      exact absurd (by rw [sideRay_eq_iterate] at hk; simpa using hk) hne
    | succ k => exact ⟨k, hk⟩
  · intro N' N'' N''' h1 h2 k' k'' k''' hk' hk'' hk''' heq
    have hu' : sideRay D G ξ σ (-(N' : ℤ)) k' ∈ Set.range (sideRay D G ξ σ (-(N'' : ℤ))) := by
      refine hconv (m₁ := -(N''' : ℤ)) (n := -(N'' : ℤ)) (m₂ := -(N' : ℤ)) (by omega) (by omega) ?_ ?_
      · exact ⟨k''', heq.symm⟩
      · exact ⟨k', rfl⟩
    obtain ⟨j, hj⟩ := hu'
    have hnext : sideRay D G ξ σ (-(N'' : ℤ)) (j + 1) = v := by
      rw [sideRay_succ, hj, ← sideRay_succ]; exact hk'
    have : j + 1 = k'' + 1 := hinj (-(N'' : ℤ)) (hnext.trans hk''.symm)
    have hjk : j = k'' := by omega
    rw [← hjk]; exact hj

end Cores

/-- **Entry neighbours** (`exists_entry_neighbour`): for `χ ∈ Σ_good^+` and `v ∈ Λ_*^σ(χ)`, (a) for all
large `N` the ray `g_{-N}^σ` enters `v` from a neighbour (`x̃_{-N}^σ ≠ v` by the velocity, so `v` has index `k + 1`);
(b) the entry neighbour is convex in `N` (convexity of the vertex sets puts the common neighbour on the middle ray, which visits `v` once). -/
theorem exists_entry_neighbour_route (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} {u : Plane} (hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∃ k : ℕ, sideRay D G ξ σ (-(N : ℤ)) (k + 1) = v) ∧
      ∀ N' N'' N''' : ℕ, N' < N'' → N'' < N''' → ∀ k' k'' k''' : ℕ,
        sideRay D G ξ σ (-(N' : ℤ)) (k' + 1) = v → sideRay D G ξ σ (-(N'' : ℤ)) (k'' + 1) = v →
        sideRay D G ξ σ (-(N''' : ℤ)) (k''' + 1) = v →
        sideRay D G ξ σ (-(N' : ℤ)) k' = sideRay D G ξ σ (-(N''' : ℤ)) k''' →
        sideRay D G ξ σ (-(N'' : ℤ)) k'' = sideRay D G ξ σ (-(N' : ℤ)) k' := by
  exact hitUnique_entry_neighbour_of
    (fun h₁ h₂ _ hz₁ hz₂ =>
      mem_range_sideRay_of_mem_of_mem_route P hΩ hξ σ h₁ h₂ hz₁ hz₂)
    (hitUnique_injective_sideRay hΩ σ hξ.2.1) (hitUnique_eventually_sideStart_ne hu hξ σ) hv

/-- **Unique predecessor** (`existsUnique_pred_mem_hitSet`): a
vertex of `Λ_*^σ(χ)` has exactly one predecessor in `Λ_*^σ(χ)`, by the generic theorem
`existsUnique_pred_mem_liminfTrajSet` (trapping, injectivity, finite fibres, escape of the roots). -/
theorem existsUnique_pred_mem_hitSet_route (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} {u : Plane} (hu : IsGapDirection μ a b u) {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    ∃! u' : Vertex, u' ∈ hitSet D G ξ σ ∧ lineSucc D G ξ σ u' = v := by
  exact hitUnique_existsUnique_pred_of (hitUnique_isTrapping hΩ hξ.1.1 σ)
    (hitUnique_injective_sideRay hΩ σ hξ.2.1) (finite_lineSucc_preimage D G ξ σ)
    (hitUnique_eventually_sideStart_ne hu hξ σ) hv

/-- **The hit set is a line** (`exists_line_of_mem_sigmaSet`): for
`χ ∈ Σ_σ` the hit set `Λ_*^σ(χ)` is the range of an injective `ℓ : ℤ → ℤ²` with `ℓ (k + 1) = succ_χ (ℓ k)`, by the
generic theorem `exists_biInfinite_liminfTrajSet` (the hit set is nonempty on `Σ_σ`). -/
theorem exists_line_of_mem_sigmaSet_route (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) {ξ : CrossState D}
    (hξ : ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) :
    ∃ ℓ : ℤ → Vertex, Function.Injective ℓ ∧ (∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k)) ∧
      range ℓ = hitSet D G ξ σ := by
  exact hitUnique_exists_line_of_nonempty (hitUnique_isTrapping hΩ hξ.1.1.1 σ)
    (hitUnique_injective_sideRay hΩ σ hξ.1.2.1) (finite_lineSucc_preimage D G ξ σ)
    (hitUnique_eventually_sideStart_ne hu hξ.1 σ) hξ.2

/-- **The contour-bigeodesic lemma, third part.**
For `χ ∈ Σ_σ` the hit set is the vertex set of one injective oriented line `ℓ` along `𝒢_{u_σ(ω)}(ω)`, every step of
which is a tight successor of `b_{u_σ}`, every finite subpath of which is a geodesic calibrated by `b_{u_σ}`, and
whose forward rays lie in `𝒪_J(ℓ(k))` and coalesce with `g_0^σ`. The line comes from `exists_line_of_mem_sigmaSet`; at `ℓ k` the tight-trajectory lemma gives the tight steps
and the calibration (`fieldRay (ℓ k) j = ℓ (k + j)` by `iterate_line`); the forward-ray lemma at `ℓ k ∈ Λ_*^σ` gives the rest. -/
theorem lem_contour_bigeo_iii_route (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) {ξ : CrossState D}
    (hξ : ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ) :
    ∃ ℓ : ℤ → Vertex, Function.Injective ℓ ∧ range ℓ = hitSet D G ξ σ ∧
      (∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k)) ∧
      (∀ k : ℤ, IsTightSuccessor ξ.ω (D.b ξ.ω (sideTime D ξ σ)) (ℓ k) (ℓ (k + 1))) ∧
      (∀ i j : ℤ, i ≤ j →
        (passageTime ξ.ω (ℓ i) (ℓ j) : ℝ) = D.b ξ.ω (sideTime D ξ σ) (ℓ i) (ℓ j)) ∧
      ∀ k : ℤ, fieldRay G ξ.ω (sideTime D ξ σ) (ℓ k) ∈ gapRays Ga Gb ξ.ω (ℓ k) ∧ Coalesce (fieldRay G ξ.ω (sideTime D ξ σ) (ℓ k)) (sideRay D G ξ σ 0) := by
  obtain ⟨ℓ, hinj, hs, hrange⟩ :=
    exists_line_of_mem_sigmaSet_route P hΩ hu σ hξ
  have hmem : ∀ k : ℤ, ℓ k ∈ hitSet D G ξ σ := fun k => hrange ▸ ⟨k, rfl⟩
  have hit : ∀ (k : ℤ) (j : ℕ), fieldRay G ξ.ω (sideTime D ξ σ) (ℓ k) j = ℓ (k + j) := fun k j => by
    rw [fieldRay_eq_iterate]
    exact iterate_line (fun k => (hs k).symm) k j
  have hω : ξ.ω ∈ Ω := hξ.1.2.1
  refine ⟨ℓ, hinj, hrange, hs, fun k => ?_, fun i j hij => ?_, fun k => ?_⟩
  · have h := (fieldRay_tight_bigeodesic_route P hΩ σ hω (ℓ k)).1 0
    have h0 := hit k 0
    have h1 := hit k 1
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    rw [h0, h1] at h
    exact h
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    have hj : j = i + m := by omega
    have h := (fieldRay_tight_bigeodesic_route P hΩ σ hω (ℓ i)).2.1 m
    rw [hit i m, ← hj] at h
    exact h
  · obtain ⟨-, hgap, hcoal⟩ := forward_ray_coalesce_route P hΩ hξ.1 σ (hmem k)
    exact ⟨hgap, hcoal 0⟩

end AhlbergHoffman.A2.PartE
