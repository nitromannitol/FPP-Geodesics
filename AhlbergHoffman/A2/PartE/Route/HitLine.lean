/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.Trajectory
public import AhlbergHoffman.A2.PartE.Infra.TrajectoryLine
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.Trap
public import AhlbergHoffman.A2.PartE.Route.PocketExitTight

/-!
# Trapping in convexity form, stabilization, tight trajectories, forward rays

Facts for the contour-bigeodesic lemma.

* `mem_range_sideRay_of_mem_of_mem_route`: the trapping property in the form of convexity of the vertex sets,
  `V(g_{m₁}^σ) ∩ V(g_{m₂}^σ) ⊆ V(g_n^σ)` for `m₁ < n < m₂`. The first-common-vertex form of trapping
  (`mem_range_sideRay_of_firstCommon_route`) is the trapping property `IsTrapping` of the successor map
  `lineSucc` at the roots `sideStart`, and `mem_trajSet_of_le_of_le` turns it into convexity.
* `mem_hitSet_of_frequently_route`: a vertex on `g_{-N}^σ` for infinitely many `N` lies on it for all large
  `N`, by convexity.
* `fieldRay_tight_bigeodesic_route`: the trajectory `γ_{u_σ}(x; ω)` is `b_{u_σ}`-tight, calibrated by `b_{u_σ}`
  and injective.
* `forward_ray_coalesce_route`: for `v` in the hit set the forward ray `γ_{u_σ}(v; ω)` is the tail of `g_{-N}^σ`
  for all large `N`, lies in `𝒪_J(v)`, and coalesces with every `g_n^σ`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Trapping

variable {D : VarData} {G : ContourField}

/-- The first-common-vertex form of trapping gives `IsTrapping` of the successor map `lineSucc` at
the roots `sideStart`. -/
theorem hitLine_isTrapping_of_firstCommon (ξ : CrossState D) (σ : Bool)
    (h : ∀ {m₁ n m₂ : ℤ}, m₁ < n → n < m₂ → ∀ {i j : ℕ},
      sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j →
      (∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j') →
        sideRay D G ξ σ m₁ i ∈ Set.range (sideRay D G ξ σ n)) :
    IsTrapping (lineSucc D G ξ σ) (sideStart D ξ σ) := by
  intro m₁ n m₂ h₁ h₂ i hi hfirst
  obtain ⟨j, hj⟩ := hi
  have hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j := by
    rw [sideRay_eq_iterate, sideRay_eq_iterate]; exact hj.symm
  have hf : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j' := by
    intro i' hi' j' hne
    apply hfirst i' hi'
    exact ⟨j', by rw [sideRay_eq_iterate, sideRay_eq_iterate] at hne; exact hne.symm⟩
  have := h h₁ h₂ hij hf
  rw [range_sideRay_eq_trajSet] at this
  rw [sideRay_eq_iterate] at this
  exact this

/-- Trapping gives convexity of the vertex sets of the rays. -/
theorem hitLine_mem_range_of_trapping {ξ : CrossState D} {σ : Bool}
    (htrap : IsTrapping (lineSucc D G ξ σ) (sideStart D ξ σ)) {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂)
    {z : Vertex} (hz₁ : z ∈ Set.range (sideRay D G ξ σ m₁)) (hz₂ : z ∈ Set.range (sideRay D G ξ σ m₂)) :
    z ∈ Set.range (sideRay D G ξ σ n) := by
  rw [range_sideRay_eq_trajSet] at hz₁ hz₂ ⊢
  exact mem_trajSet_of_le_of_le htrap h₁.le h₂.le hz₁ hz₂

/-- A vertex on `g_{-N}^σ` for infinitely many `N`, with the convexity of the vertex sets, is in the hit set. -/
theorem hitLine_mem_hitSet_of_convex {ξ : CrossState D} {σ : Bool}
    (hconv : ∀ {m₁ n m₂ : ℤ}, m₁ < n → n < m₂ → ∀ {z : Vertex},
      z ∈ Set.range (sideRay D G ξ σ m₁) → z ∈ Set.range (sideRay D G ξ σ m₂) →
        z ∈ Set.range (sideRay D G ξ σ n))
    {z : Vertex} (hz : ∃ᶠ N : ℕ in atTop, z ∈ Set.range (sideRay D G ξ σ (-(N : ℤ)))) :
    z ∈ hitSet D G ξ σ := by
  obtain ⟨N₁, hN₁⟩ := hz.exists
  rw [mem_hitSet]
  refine ⟨max N₁ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨N₂, hN₂, hmem⟩ := (Filter.frequently_atTop.1 hz) N
  have hN₁N : N₁ ≤ N := (le_max_left _ _).trans hN
  rcases hN₁N.eq_or_lt with rfl | hlt
  · exact hN₁
  rcases hN₂.eq_or_lt with rfl | hlt₂
  · exact hmem
  exact hconv (m₁ := -(N₂ : ℤ)) (n := -(N : ℤ)) (m₂ := -(N₁ : ℤ)) (by omega) (by omega) hmem hN₁

end Trapping

/-- **Trapping in convexity form** (`mem_range_sideRay_of_mem_of_mem`):
for `χ ∈ Σ_good^+`, integers `m₁ < n < m₂` and a vertex `z` on both `g_{m₁}^σ` and `g_{m₂}^σ`, `z` lies on `g_n^σ`.
The first common vertex of `g_{m₁}^σ`, `g_{m₂}^σ` lies on `g_n^σ` (the first-common-vertex form of trapping, using `hξ.1.1 : ξ ∈ Σ_cross`), which is the
trapping property of the successor map `lineSucc` from the roots `x̃_n^σ`; convexity of the vertex sets follows. -/
theorem mem_range_sideRay_of_mem_of_mem_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {m₁ n m₂ : ℤ} (h₁ : m₁ < n) (h₂ : n < m₂) {z : Vertex}
    (hz₁ : z ∈ range (sideRay D G ξ σ m₁)) (hz₂ : z ∈ range (sideRay D G ξ σ m₂)) :
    z ∈ range (sideRay D G ξ σ n) := by
  exact hitLine_mem_range_of_trapping
    (hitLine_isTrapping_of_firstCommon ξ σ fun hm₁ hm₂ _ _ hij hfirst =>
      mem_range_sideRay_of_firstCommon_route hΩ hξ.1.1 σ hm₁ hm₂ hij hfirst)
    h₁ h₂ hz₁ hz₂

/-- **Stabilization of the hit set** (`mem_hitSet_of_frequently`): a vertex
on `g_{-N}^σ(χ)` for infinitely many `N` lies in `Λ_*^σ(χ)`; convexity puts it on `g_{-N}^σ` for every `N` from the first
hit on. -/
theorem mem_hitSet_of_frequently_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {z : Vertex}
    (hz : ∃ᶠ N : ℕ in atTop, z ∈ range (sideRay D G ξ σ (-(N : ℤ)))) :
    z ∈ hitSet D G ξ σ :=
  hitLine_mem_hitSet_of_convex
    (fun h₁ h₂ _ hz₁ hz₂ =>
      mem_range_sideRay_of_mem_of_mem_route P hΩ hξ σ h₁ h₂ hz₁ hz₂)
    hz

/-- **Tight trajectories** (`fieldRay_tight_bigeodesic`): for
`ω ∈ Ω` and every vertex `x`, the trajectory `γ = γ_{u_σ(ω)}(x; ω)` has every step a tight successor of `b_{u_σ}^ω`,
is calibrated by `b_{u_σ}^ω` (`T_ω(x, γ_m) = b_u^ω(x, γ_m)`) and is injective. The parameter `u_σ` lies in
`K(ω) ∩ (0, 𝔏(ω))`, so `γ` is `b_u`-tight (`graph_tight`); `b_u` is additive and dominated (`VariationPath`);
`mem_rays_of_isTightSuccessor` gives the calibration and a geodesic ray, which is injective as `ω > 0`. -/
theorem fieldRay_tight_bigeodesic_route (P : Measure Config) {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (σ : Bool) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (x : Vertex) :
    (∀ k : ℕ, IsTightSuccessor ξ.ω (D.b ξ.ω (sideTime D ξ σ)) (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1))) ∧
      (∀ m : ℕ, (passageTime ξ.ω x (fieldRay G ξ.ω (sideTime D ξ σ) x m) : ℝ) = D.b ξ.ω (sideTime D ξ σ) x (fieldRay G ξ.ω (sideTime D ξ σ) x m)) ∧
      Function.Injective (fieldRay G ξ.ω (sideTime D ξ σ) x) := by
  have hV := hΩ.path ξ.ω hξ
  have hnu := pocketTight_sideTime_mem hΩ hξ σ
  have hIcc : sideTime D ξ σ ∈ Icc 0 (D.L ξ.ω) := Ioo_subset_Icc_self hnu.2
  have htight := (hΩ.graph_tight ξ.ω hξ _ hnu x).1
  have hstep : ∀ k : ℕ, IsTightSuccessor ξ.ω (D.b ξ.ω (sideTime D ξ σ))
      (fieldRay G ξ.ω (sideTime D ξ σ) x k) (fieldRay G ξ.ω (sideTime D ξ σ) x (k + 1)) :=
    fun k => isTightSuccessor_of_tightFor htight k
  have hray := AhlbergHoffman.A2.PartA.mem_rays_of_isTightSuccessor (hV.additive _ hIcc)
    (hV.dominated _ hIcc) hstep
  refine ⟨hstep, fun m => (hray.2 0 m (Nat.zero_le m)).symm,
    AhlbergHoffman.R418.isRay_injective_of_pos (hΩ.metric ξ.ω hξ).1 hray.1.2⟩

/-- The forward ray from a vertex of the hit set is the tail of `g_{-N}^σ` for all large `N`. -/
theorem hitLine_tail_of_mem_hitSet {D : VarData} {G : ContourField} {ξ : CrossState D} {σ : Bool}
    {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, ∀ j : ℕ,
      sideRay D G ξ σ (-(N : ℤ)) (k + j) = fieldRay G ξ.ω (sideTime D ξ σ) v j := by
  obtain ⟨N₀, -, hN⟩ := mem_hitSet.1 hv
  refine ⟨N₀, fun N hN' => ?_⟩
  obtain ⟨k, hk⟩ := hN N hN'
  refine ⟨k, fun j => ?_⟩
  rw [sideRay_eq_iterate, fieldRay_eq_iterate, add_comm, Function.iterate_add_apply,
    ← sideRay_eq_iterate, hk]

/-- The forward ray from a vertex of the hit set coalesces with every `g_n^σ`, when all the `g_m^σ` coalesce. -/
theorem hitLine_coalesce_of_tail {D : VarData} {G : ContourField} {ξ : CrossState D} {σ : Bool}
    (hall : ∀ m n : ℤ, Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) {v : Vertex}
    (hv : v ∈ hitSet D G ξ σ) (n : ℤ) :
    Coalesce (fieldRay G ξ.ω (sideTime D ξ σ) v) (sideRay D G ξ σ n) := by
  obtain ⟨N₀, hN⟩ := hitLine_tail_of_mem_hitSet hv
  obtain ⟨k, hk⟩ := hN N₀ le_rfl
  obtain ⟨i, i', hii⟩ := hall (-(N₀ : ℤ)) n
  refine ⟨i, i' + k, fun a => ?_⟩
  rw [← hk (i + a), show k + (i + a) = i + (k + a) by ring, hii (k + a),
    show i' + (k + a) = i' + k + a by ring]

/-- **Forward rays** (`forward_ray_coalesce`): for
`χ ∈ Σ_good^+` and `v ∈ Λ_*^σ(χ)`, the forward ray `γ_{u_σ(ω)}(v; ω)` is the tail of `g_{-N}^σ` for all large `N`
(`v ∈ V(g_{-N}^σ)` and `fieldRay_add`), lies in `𝒪_J(v)` (`graph_tight` at `u_σ ∈ K(ω) ∩ (0, 𝔏(ω))`), and coalesces
with every `g_n^σ` (all `g_n^σ` coalesce on `Σ_good^+`). -/
theorem forward_ray_coalesce_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} {ξ : CrossState D}
    (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) (σ : Bool) {v : Vertex} (hv : v ∈ hitSet D G ξ σ) :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, ∀ j : ℕ, sideRay D G ξ σ (-(N : ℤ)) (k + j) = fieldRay G ξ.ω (sideTime D ξ σ) v j) ∧
      fieldRay G ξ.ω (sideTime D ξ σ) v ∈ gapRays Ga Gb ξ.ω v ∧ ∀ n : ℤ, Coalesce (fieldRay G ξ.ω (sideTime D ξ σ) v) (sideRay D G ξ σ n) := by
  have hall : ∀ m n : ℤ, Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n) := by
    cases σ
    · exact hξ.2.2.2.1
    · exact hξ.2.2.2.2.1
  exact ⟨hitLine_tail_of_mem_hitSet hv,
    (hΩ.graph_tight ξ.ω hξ.2.1 _ (pocketTight_sideTime_mem hΩ hξ.2.1 σ) v).2,
    hitLine_coalesce_of_tail hall hv⟩

end AhlbergHoffman.A2.PartE
