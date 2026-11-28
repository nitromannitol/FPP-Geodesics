/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.RaySegment
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helpers: tails deep in the lower half-plane (path geometry)

Source: Part I, Section 11 (start each negative tail deep below the interface
so that its remaining edges lie in H⁻ and the reflected (11.1a) holds at its start; its paths to its own late vertices
minimize in ω⁻; each tail agrees with the prescribed limiting ray there).

Deterministic facts: a compact set of unit vectors in the open lower half-plane gives a uniform lower cone
`z₂ ≤ -c |z|` for all terminals `z → K`; two configurations that agree in `{y₂ ≤ -1}` have the same cost on every walk
inside it; a ray tending to `K` starts, deep in the cone, geodesic segments of `ω` that are eventually geodesics of
the completion `ω'`; and such a ray coincides with the prescribed ray from its start.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.LowerTailsCoalesceAux

open SimpleGraph

/-! ### The lower cone -/

theorem toPlane_apply_one (z : ℤ × ℤ) : toPlane z 1 = z.2 := by simp [toPlane]

/-- A compact set of unit vectors in the open lower half-plane gives a uniform cone `z₂ ≤ -c |z|` for `z → K`. -/
theorem exists_lowerCone {K : Set Plane} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hK1 : ∀ u ∈ K, ‖u‖ = 1 ∧ u 1 < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in toContact K, (z.2 : ℝ) ≤ -(c * ‖toPlane z‖) := by
  have hcont : Continuous fun u : Plane => u 1 := (continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)
  obtain ⟨u₀, hu₀K, hu₀⟩ := hKc.exists_isMaxOn hKne hcont.continuousOn
  have ha : u₀ 1 < 0 := (hK1 u₀ hu₀K).2
  have hopen : IsOpen {u : Plane | u 1 < u₀ 1 / 2} := isOpen_lt hcont continuous_const
  have hsub : K ⊆ {u : Plane | u 1 < u₀ 1 / 2} := fun u hu => by
    have h := hu₀ hu
    show u 1 < u₀ 1 / 2
    have h' : u 1 ≤ u₀ 1 := h
    linarith
  have hT : Tendsto unitDir (toContact K) (𝓝ˢ K) := tendsto_comap.mono_left inf_le_right
  refine ⟨-(u₀ 1) / 2, by linarith, ?_⟩
  filter_upwards [hT.eventually (hopen.mem_nhdsSet.2 hsub)] with z hz
  have hz : unitDir z 1 < u₀ 1 / 2 := hz
  have hnorm : ‖toPlane z‖ ≠ 0 := by
    intro h0
    have h1 : toPlane z = 0 := norm_eq_zero.1 h0
    have : unitDir z 1 = 0 := by simp [unitDir, h1]
    linarith
  have h1 : unitDir z 1 = ‖toPlane z‖⁻¹ * z.2 := by
    simp [unitDir, toPlane_apply_one]
  have h2 : (z.2 : ℝ) = ‖toPlane z‖ * unitDir z 1 := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]
  rw [h2]
  have := mul_le_mul_of_nonneg_left hz.le (norm_nonneg (toPlane z))
  linarith

/-! ### Costs of walks inside the lower half-plane -/

/-- Two configurations that agree in `{y₂ ≤ -1}` have the same cost on every walk inside it. -/
theorem walkCost_eq_of_support {ω ω' : Config}
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e)
    {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : ∀ w ∈ p.support, w.2 ≤ -1) :
    walkCost ω' p = walkCost ω p := by
  unfold walkCost
  congr 1
  refine List.map_congr_left fun d hd => hagree _ fun v hv => ?_
  have hv' : v = d.fst ∨ v = d.snd := by
    simpa [Dart.edge, Sym2.mem_iff] using hv
  rcases hv' with rfl | rfl
  · exact hp _ (p.dart_fst_mem_support_of_mem_darts hd)
  · exact hp _ (p.dart_snd_mem_support_of_mem_darts hd)

/-- A geodesic of `ω` inside `{y₂ ≤ -1}` between two sites with equal passage times is a geodesic of `ω'`. -/
theorem isGeodesic_of_agree {ω ω' : Config}
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e)
    {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : ∀ w ∈ p.support, w.2 ≤ -1) (hg : IsGeodesic ω p)
    (hT : passageTime ω u v = passageTime ω' u v) : IsGeodesic ω' p := by
  unfold IsGeodesic at hg ⊢
  rw [walkCost_eq_of_support hagree p hp, hg, hT]

/-! ### Segments of rays -/

theorem tendsto_add_left_nat (N : ℕ) : Tendsto (fun M : ℕ => N + M) atTop atTop :=
  tendsto_atTop_mono (fun M => Nat.le_add_left M N) tendsto_id

/-- The vertices of a segment of a ray are vertices of the ray. -/
theorem mem_support_raySegment {g : ℕ → ℤ × ℤ} {hg : ∀ k, grid.Adj (g k) (g (k + 1))} {i n : ℕ}
    {w : ℤ × ℤ} (hw : w ∈ (raySegment g hg i n).support) : ∃ j : ℕ, j ≤ n ∧ w = g (i + j) := by
  rw [Glue.support_raySegment] at hw
  simp only [List.mem_map, List.mem_range] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  exact ⟨j, by omega, rfl⟩

/-- The `k`-th vertex of a segment of a ray. -/
theorem getVert_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n k : ℕ)
    (hk : k ≤ n) : (raySegment g hg i n).getVert k = g (i + k) := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [Glue.length_raySegment]; exact hk)]
  simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range]

/-- Deep in the lower cone, the late segments of a ray of `ω` from a far start `t N` are geodesics of `ω'`:
the start satisfies the reflected (11.1a), all later vertices lie in `{y₂ ≤ -1}`, and `t` tends to `K ⊆ U`. -/
theorem exists_start_geodesic (ω ω' : Config) (U K : Set Plane) (hKU : K ⊆ U) (c R₀ : ℝ) (hc : 0 < c)
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e)
    (hcone : ∀ᶠ z in toContact K, (z.2 : ℝ) ≤ -(c * ‖toPlane z‖))
    (hT : ∀ x : ℤ × ℤ, R₀ ≤ ‖toPlane x‖ → (x.2 : ℝ) ≤ -(c * ‖toPlane x‖) →
      ∀ᶠ z in toContact U, passageTime ω x z = passageTime ω' x z)
    (t : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (t k) (t (k + 1)))
    (hgeo : ∀ i n, IsGeodesic ω (raySegment t hg i n)) (ht : Tendsto t atTop (toContact K)) :
    ∃ N : ℕ, ∀ᶠ M in atTop, IsGeodesic ω' (raySegment t hg N M) := by
  have hbig : ∀ᶠ z in toContact K, max R₀ (max 1 (1 / c)) ≤ ‖toPlane z‖ :=
    (Shape.tendsto_norm_toPlane_cofinite.eventually_ge_atTop _).filter_mono inf_le_left
  have hE : ∀ᶠ z in toContact K,
      R₀ ≤ ‖toPlane z‖ ∧ (z.2 : ℝ) ≤ -(c * ‖toPlane z‖) ∧ (z.2 : ℝ) ≤ -1 := by
    filter_upwards [hbig, hcone] with z h1 h2
    refine ⟨le_trans (le_max_left _ _) h1, h2, ?_⟩
    have h3 : 1 / c ≤ ‖toPlane z‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1
    rw [div_le_iff₀ hc] at h3
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hE)
  have hN0 := hN N le_rfl
  have h1 : ∀ᶠ z in toContact K, passageTime ω (t N) z = passageTime ω' (t N) z :=
    (hT _ hN0.1 hN0.2.1).filter_mono (toContact_mono hKU)
  have h2 : ∀ᶠ M in atTop, passageTime ω (t N) (t (N + M)) = passageTime ω' (t N) (t (N + M)) :=
    (ht.comp (tendsto_add_left_nat N)).eventually h1
  refine ⟨N, h2.mono fun M hM => ?_⟩
  refine isGeodesic_of_agree hagree _ ?_ (hgeo N M) hM
  intro w hw
  obtain ⟨j, -, rfl⟩ := mem_support_raySegment hw
  exact_mod_cast (hN (N + j) (by omega)).2.2

/-- A ray tending to `K` whose late segments from `t N` are geodesics of `ω'` coincides, from `N` on, with the prescribed
ray `G (t N)`. -/
theorem tail_eq_family {ω' : Config} {K : Set Plane} (G : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ (x : ℤ × ℤ) (i : ℕ), ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, IsGeodesic ω' p →
      ∀ j : ℕ, j ≤ i → p.getVert j = G x j)
    (t : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (t k) (t (k + 1))) (N : ℕ)
    (hN : ∀ᶠ M in atTop, IsGeodesic ω' (raySegment t hg N M)) (ht : Tendsto t atTop (toContact K)) :
    ∀ j : ℕ, t (N + j) = G (t N) j := by
  intro j
  have h1 : ∀ᶠ M in atTop, ∀ p : grid.Walk (t N) (t (N + M)), IsGeodesic ω' p →
      ∀ j' : ℕ, j' ≤ j → p.getVert j' = G (t N) j' :=
    (ht.comp (tendsto_add_left_nat N)).eventually (hG (t N) j)
  obtain ⟨M, ⟨hM1, hM2⟩, hM3⟩ := ((h1.and hN).and (eventually_ge_atTop j)).exists
  have := hM1 _ hM2 j le_rfl
  rwa [getVert_raySegment t hg N M j hM3] at this

end AhlbergHoffman.Ordinary.LowerTailsCoalesceAux
