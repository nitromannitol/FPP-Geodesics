/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.TrajectoryLine

/-!
# The tightness cases and the pigeonhole

Third step of the gap-emptiness theorem. Both statements are pathwise: only
`ξ.ω ∈ Ω` is assumed.

* `sub_le_of_mem_range_sideRay_route`: if
  `|(B_a - b_{u_σ})(x̃_0^-, y)| ≤ M₀` at the root `y = g_{-N}^σ(0)`, then `(B_a - b_{u_σ})(x̃_0^-, w) ≤ M₀` for every
  vertex `w` of `g_{-N}^σ`. The ray `g_{-N}^σ = γ_{u_σ}(y; ω)` is `b_{u_σ}`-tight, so `b_{u_σ}(y, w) = T(y, w) ≥
  b_0(y, w)` (domination), and additivity of the cocycles splits `(B_a - b_{u_σ})(x̃_0^-, w)` at `y`.
* `exists_frequently_mem_sideRay_route` (finiteness and pigeonhole): the divergence of the canonical rays makes
  `{z ∈ V(G_a(x)) : (B_a - b_{u_σ})(x, z) ≤ M₀}` finite for both signs, so the vertices `w_N`, `N ∈ S`, with their
  signs take finitely many values and one pair `(σ, z_*)` occurs for infinitely many `N`.

The common fact is `pocketTight_sideTime_mem`: for `ω ∈ Ω` and any time `t ∈ (0, 𝔏(ω))` (not only a good time) the
nearest parameters `t^∓` lie in `K(ω) ∩ (0, 𝔏(ω))`, so `u_σ ∈ K(ω) ∩ (0, 𝔏(ω))`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Common

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- For `ω ∈ Ω` and every `t ∈ (0, 𝔏(ω))`, the nearest parameters `t^∓` lie in `K(ω) ∩ (0, 𝔏(ω))`. -/
theorem pocketTight_nearest_mem (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω)
    {t : ℝ} (ht : t ∈ Ioo 0 (D.L ω)) :
    D.tLower ω t (Ioo_subset_Icc_self ht) ∈ D.nodes ω ∩ Ioo 0 (D.L ω) ∧
      D.tUpper ω t (Ioo_subset_Icc_self ht) ∈ D.nodes ω ∩ Ioo 0 (D.L ω) := by
  have hV := hΩ.path ω hω
  have hti : t ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self ht
  obtain ⟨hlow, hlow_le⟩ := D.tLower_mem ω hti
  obtain ⟨hup, hup_ge⟩ := D.tUpper_mem ω hti
  refine ⟨⟨hlow, ?_, lt_of_le_of_lt hlow_le.2 ht.2⟩, hup, lt_of_lt_of_le ht.1 hup_ge.1, ?_⟩
  · obtain ⟨n, hn⟩ := hV.exists_selected_lt ht.1
    have hn' := (hV.selected_interior n).1
    exact lt_of_lt_of_le hn'.1
      (D.le_tLower ω hti ⟨D.τ_mem_nodes ω n, hn'.1.le, hn.le⟩)
  · obtain ⟨n, hn⟩ := hV.exists_lt_selected ht.2
    have hn' := (hV.selected_interior n).1
    exact lt_of_le_of_lt (D.tUpper_le ω hti ⟨D.τ_mem_nodes ω n, hn.le, hn'.2.le⟩) hn'.2

/-- For `ω ∈ Ω`, the parameter `u_σ = t^±` of a state lies in `K(ω) ∩ (0, 𝔏(ω))`. -/
theorem pocketTight_sideTime_mem (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ.ω ∈ Ω) (σ : Bool) : sideTime D ξ σ ∈ D.nodes ξ.ω ∩ Ioo 0 (D.L ξ.ω) := by
  have h := pocketTight_nearest_mem hΩ hξ ξ.time_window
  unfold sideTime
  cases σ
  · exact h.2
  · exact h.1

/-- Every side ray is a trajectory of the arrow field at the parameter `u_σ`. -/
theorem pocketTight_sideRay_eq (ξ : CrossState D) (σ : Bool) (n : ℤ) :
    ∃ x : Vertex, sideRay D G ξ σ n = fieldRay G ξ.ω (sideTime D ξ σ) x := by
  cases σ
  · exact ⟨xMinus D ξ n, rfl⟩
  · exact ⟨xPlus D ξ n, rfl⟩

end Common

section Tight

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- A `b`-tight ray is calibrated by `b` between any two of its vertices. -/
theorem pocketTight_b_eq_passage {ω : Config} {B : Cocycle} (hadd : Additive B)
    (hdom : ∀ x y, |B x y| ≤ (passageTime ω x y : ℝ)) {g : Ray} (hg : TightFor ω B g) (k : ℕ) :
    B (g 0) (g k) = (passageTime ω (g 0) (g k) : ℝ) :=
  (AhlbergHoffman.A2.PartA.mem_rays_of_isTightSuccessor hadd hdom
    (fun k => isTightSuccessor_of_tightFor hg k)).2 0 k (Nat.zero_le k)

/-- The tightness cases of the pocket exit: `(B_a - b_{u_σ})(x̃_0^-, w) ≤ M₀` for every vertex `w` of
`g_{-N}^σ` as soon as `|(B_a - b_{u_σ})(x̃_0^-, y)| ≤ M₀` at its root `y`. -/
theorem sub_le_of_mem_range_sideRay_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (σ : Bool) (N : ℕ)
    {M₀ : ℝ} (hM : |D.b ξ.ω 0 (xMinus D ξ 0) (sideRay D G ξ σ (-(N : ℤ)) 0) -
        D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) (sideRay D G ξ σ (-(N : ℤ)) 0)| ≤ M₀)
    {w : Vertex} (hw : w ∈ range (sideRay D G ξ σ (-(N : ℤ)))) :
    D.b ξ.ω 0 (xMinus D ξ 0) w - D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) w ≤ M₀ := by
  have hV := hΩ.path ξ.ω hξ
  have hnu := pocketTight_sideTime_mem hΩ hξ σ
  have hIcc : sideTime D ξ σ ∈ Icc 0 (D.L ξ.ω) := Ioo_subset_Icc_self hnu.2
  have h0Icc : (0 : ℝ) ∈ Icc 0 (D.L ξ.ω) := ⟨le_rfl, hV.length_pos.le⟩
  obtain ⟨x, hx⟩ := pocketTight_sideRay_eq (D := D) (G := G) ξ σ (-(N : ℤ))
  have htight := (hΩ.graph_tight ξ.ω hξ _ hnu x).1
  rw [hx] at hM hw
  obtain ⟨k, rfl⟩ := hw
  set g : Ray := fieldRay G ξ.ω (sideTime D ξ σ) x with hg
  set u₀ : ℝ := sideTime D ξ σ with hu₀
  set x₀ : Vertex := xMinus D ξ 0 with hx₀
  have hadd0 := hV.additive 0 h0Icc
  have haddu := hV.additive u₀ hIcc
  have hdom0 := hV.dominated 0 h0Icc
  have hdomu := hV.dominated u₀ hIcc
  have hcal := pocketTight_b_eq_passage haddu hdomu htight k
  have hle : D.b ξ.ω 0 (g 0) (g k) ≤ D.b ξ.ω u₀ (g 0) (g k) := by
    rw [hcal]
    exact (le_abs_self _).trans (hdom0 _ _)
  have s0 := hadd0 x₀ (g 0) (g k)
  have su := haddu x₀ (g 0) (g k)
  have h1 := (le_abs_self _).trans hM
  linarith

end Tight

section Pigeonhole

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- Display (6.1) at `x = x̃_0^-`: along `V(G_a(x))`, only finitely many vertices `z` have
`(B_a - b_{u_σ})(x, z) ≤ M₀`. -/
theorem pocketTight_finite_le (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ.ω ∈ Ω) (σ : Bool) (M₀ : ℝ) :
    {z : Vertex | z ∈ range (Ga ξ.ω (xMinus D ξ 0)) ∧
      D.b ξ.ω 0 (xMinus D ξ 0) z - D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) z ≤ M₀}.Finite := by
  have hT := (hΩ.diverge ξ.ω hξ (xMinus D ξ 0)).2 _ (pocketTight_sideTime_mem hΩ hξ σ)
  have hev := hT.eventually_gt_atTop M₀
  rw [Filter.eventually_inf_principal, Filter.eventually_cofinite] at hev
  refine hev.subset ?_
  rintro z ⟨hz, hle⟩ hcon
  exact absurd (hcon hz) (not_lt.mpr hle)

/-- Finiteness and pigeonhole: if for infinitely many `N` there are a sign `σ` and a
vertex `w` of `G_a(x̃_0^-)` on `g_{-N}^σ` with `(B_a - b_{u_σ})(x̃_0^-, w) ≤ M₀`, then some vertex `z_*` lies on
`g_{-N}^σ` for infinitely many `N`, for one sign `σ`. -/
theorem exists_frequently_mem_sideRay_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω) (M₀ : ℝ) (S : Set ℕ)
    (hS : S.Infinite) (hw : ∀ N ∈ S, ∃ σ : Bool, ∃ w ∈ range (Ga ξ.ω (xMinus D ξ 0)),
      w ∈ range (sideRay D G ξ σ (-(N : ℤ))) ∧
        D.b ξ.ω 0 (xMinus D ξ 0) w - D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) w ≤ M₀) :
    ∃ σ : Bool, ∃ z : Vertex, ∃ᶠ N : ℕ in atTop, z ∈ range (sideRay D G ξ σ (-(N : ℤ))) := by
  by_contra hno
  have hfinN : ∀ (σ : Bool) (z : Vertex),
      {N : ℕ | z ∈ range (sideRay D G ξ σ (-(N : ℤ)))}.Finite := fun σ z => by
    by_contra hinf
    exact hno ⟨σ, z, Nat.frequently_atTop_iff_infinite.mpr hinf⟩
  choose! σf wf hwf using hw
  have hsub : S ⊆ ⋃ σ : Bool, ⋃ z ∈ {z : Vertex | z ∈ range (Ga ξ.ω (xMinus D ξ 0)) ∧
      D.b ξ.ω 0 (xMinus D ξ 0) z - D.b ξ.ω (sideTime D ξ σ) (xMinus D ξ 0) z ≤ M₀},
      {N : ℕ | z ∈ range (sideRay D G ξ σ (-(N : ℤ)))} := by
    intro N hN
    obtain ⟨h1, h2, h3⟩ := hwf N hN
    simp only [mem_iUnion]
    exact ⟨σf N, wf N, ⟨h1, h3⟩, h2⟩
  exact hS ((Set.finite_iUnion fun σ =>
    (pocketTight_finite_le hΩ hξ σ M₀).biUnion fun z _ => hfinN σ z).subset hsub)

end Pigeonhole

end AhlbergHoffman.A2.PartE
