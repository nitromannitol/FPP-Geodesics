/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Shift

/-!
# The `stability` lemma: consistency of the extremes

`upper_suffix`: if `y = G⁺(x)_j`, the suffix of `G⁺(x)` from `y` is `G⁺(y)`. Otherwise the upper
extreme `h` at `y` ends strictly above that suffix, hence above `G⁺(x)` and below an upper exterior
barrier from `x`; part (d) of the `trap` lemma makes `Geo(x, hₙ) → G⁺(x)`, so these geodesics follow
`G⁺(x)` through `y` and past the split of `h` from the suffix, while uniqueness forces their part
after `y` to follow `h`.

`coalesce_of_meet`: two selected rays that meet coalesce.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Trap

variable {ω : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame}

/-- A path ending in a slope cone eventually avoids a ray ending in a disjoint higher cone. -/
theorem eventually_notMem_range_of_cones {f c : ℕ → ℤ × ℤ} (hf : Tendsto f atTop cofinite)
    {a b a' b' : ℝ} (hba : b < a') (hfc : ∀ᶠ i in atTop, F.R (f i) ∈ Planar.slopeCone a b)
    (hcc : ∀ᶠ k in atTop, F.R (c k) ∈ Planar.slopeCone a' b') :
    ∀ᶠ i in atTop, f i ∉ range c := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hcc
  have hfin : (c '' Iio K₀).Finite := (finite_Iio K₀).image c
  filter_upwards [hfc, hf.eventually hfin.compl_mem_cofinite] with i hi hfin'
  rintro ⟨k, hk'⟩
  by_cases hk : k < K₀
  · exact hfin' ⟨k, hk, hk'⟩
  · rw [← hk'] at hi
    obtain ⟨h0, -, h2⟩ := hi
    obtain ⟨-, h1', -⟩ := hK₀ k (not_lt.1 hk)
    have h0' : (0 : ℝ) < (F.R (c k)).1 := by exact_mod_cast h0
    nlinarith

/-- A path ending in a cone eventually avoids a ray ending in a disjoint lower cone. -/
theorem eventually_notMem_range_of_cones' {f a : ℕ → ℤ × ℤ} (hf : Tendsto f atTop cofinite)
    {α β α' β' : ℝ} (hba : β' < α) (hfc : ∀ᶠ i in atTop, F.R (f i) ∈ Planar.slopeCone α β)
    (hac : ∀ᶠ k in atTop, F.R (a k) ∈ Planar.slopeCone α' β') :
    ∀ᶠ i in atTop, f i ∉ range a := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hac
  have hfin : (a '' Iio K₀).Finite := (finite_Iio K₀).image a
  filter_upwards [hfc, hf.eventually hfin.compl_mem_cofinite] with i hi hfin'
  rintro ⟨k, hk'⟩
  by_cases hk : k < K₀
  · exact hfin' ⟨k, hk, hk'⟩
  · rw [← hk'] at hi
    obtain ⟨h0, h1, -⟩ := hi
    obtain ⟨-, -, h2'⟩ := hK₀ k (not_lt.1 hk)
    have h0' : (0 : ℝ) < (F.R (a k)).1 := by exact_mod_cast h0
    nlinarith

/-- A ray from `y` other than the suffix from `y = g j` of a ray `g` eventually avoids `g`. -/
theorem eventually_notMem_range_suffix (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {j : ℕ} (hh : h ∈ rays ω (g j))
    (hne : h ≠ fun n => g (j + n)) : ∀ᶠ i in atTop, h i ∉ range g := by
  have hσ := mem_rays_suffix hg j
  have ht := Glue.treeLike_of_mem_rays hu hh hσ
  have h0 : h 0 = (fun n => g (j + n)) 0 := hh.1.trans (by simp)
  have hfin : (g '' Iio j).Finite := (finite_Iio j).image g
  filter_upwards [eventually_gt_atTop (Planar.splitIndex h fun n => g (j + n)),
    (tendsto_cofinite_of_mem_rays hpos hh).eventually hfin.compl_mem_cofinite] with i hi hfin'
  rintro ⟨k, hk⟩
  by_cases hkj : k < j
  · exact hfin' ⟨k, hkj, hk⟩
  · exact ht.ne_of_lt_left h0 hne hi (j := k - j) (by rw [← hk]; congr 1; omega)

/-- **Consistency**: the suffix of `G⁺(x)` from any of its vertices
`y` is `G⁺(y)`. -/
theorem upper_suffix {B : Barriers μ ρ F} (hreg : Regular B ω) (x : ℤ × ℤ) (j : ℕ) :
    upper F μ ρ ω (upper F μ ρ ω x j) = fun n => upper F μ ρ ω x (j + n) := by
  set g := upper F μ ρ ω x with hgdef
  have hg := isTop_upper hreg x
  rw [← hgdef] at hg
  set y := g j
  set σ : ℕ → ℤ × ℤ := fun n => g (j + n) with hσdef
  have hσ : σ ∈ directedRays ω (contactArc μ ρ) y := mem_directedRays_suffix hg.1 j
  have hh := isTop_upper hreg y
  set h := upper F μ ρ ω y
  by_contra hne
  have hσh : Below F σ h := (hh.2 σ hσ).resolve_left fun e => hne e.symm
  -- `h` ends above `g`
  have hgh : Below F g h := by
    have := Planar.eventuallyBelow_congr_left (g := F.R ∘ h) (f' := F.R ∘ σ)
      (fun n => F.adj_grid (hg.1.1.2.1 n)) (tendsto_fst_of_mem hreg hg.1)
      ⟨j, 0, fun n => by simp [σ]⟩
    exact this.2 hσh
  obtain ⟨c, hc⟩ := hreg.ray_up 0 x
  have hhc : Below F h c := below_of_up hreg hc hh.1
  have hgc : Below F g c := below_of_up hreg hc hg.1
  have hcs := tendsto_fst_of_cone hreg.pos hc.1 (eventually_cone_up B 0 hc.2)
  have hδ : 0 < (B.upA 0 - F.slope B.uhi) / 2 := half_pos (by linarith [B.up_gt 0])
  have hoff : ∀ᶠ i in atTop, h i ∉ range g ∪ range c := by
    filter_upwards [eventually_notMem_range_suffix hreg.pos hreg.unique hg.1.1 hh.1.1 hne,
      eventually_notMem_range_of_cones (tendsto_cofinite_of_mem_rays hreg.pos hh.1.1)
        (by linarith [B.up_gt 0] : F.slope B.uhi + (B.upA 0 - F.slope B.uhi) / 2 < B.upA 0)
        (eventually_cone_of_isDirectedIn B hh.1.2 hδ) (eventually_cone_up B 0 hc.2)]
      with i h1 h2
    rintro (h3 | h3)
    · exact h1 h3
    · exact h2 h3
  have hright := (eventually_isRightOf_iff_below_of hreg.pos hreg.unique hg.1.1 hc.1
    hh.1.1.2.1 (tendsto_fst_of_mem hreg hg.1) hcs (tendsto_fst_of_mem hreg hh.1) hgc hoff).2
    ⟨hgh, hhc⟩
  -- geodesics from `x` to the vertices of `h`
  choose p hp _ using fun i => hreg.unique x (h i)
  have hconv := tendsto_of_isTop hreg hg hc p hp (tendsto_cofinite_of_mem_rays hreg.pos hh.1.1)
    (fun δ hδ => eventually_cone_of_isDirectedIn B hh.1.2 hδ) hright
  obtain ⟨hs1, hs2⟩ := Planar.splitIndex_spec (g := h) (h := σ) (hh.1.1.1.trans (by simp [σ, y]))
    (Ne.symm (Ne.symm hne))
  set s := Planar.splitIndex h σ
  obtain ⟨i, hi, hagree⟩ := ((eventually_ge_atTop (s + 1)).and
    (hconv (j + s + 1))).exists
  -- the part of `Geo(x, h i)` after `y`
  have hpj : (p i).getVert j = y := hagree j (by omega)
  set q := ((p i).drop j).copy hpj rfl
  have hq : IsGeodesic ω q := by
    have := isGeodesic_drop (hp i) j
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this, hpj]
  obtain ⟨hql, hqh⟩ := walk_eq_ray_of_getVert_eq hreg.unique hq hh.1.1 le_rfl
    (by rw [SimpleGraph.Walk.getVert_length] : q.getVert q.length = h i)
  have e1 : q.getVert (s + 1) = h (s + 1) := hqh (s + 1) (by omega)
  have e2 : q.getVert (s + 1) = σ (s + 1) := by
    simp only [q, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
    exact hagree (j + (s + 1)) (by omega)
  exact hs2 (e1.symm.trans e2)

/-- The selected rays from a vertex of a selected ray and its suffix agree, so two selected rays
that meet coalesce. -/
theorem coalesce_of_meet {B : Barriers μ ρ F} (hreg : Regular B ω) {x y : ℤ × ℤ} {i j : ℕ}
    (h : upper F μ ρ ω x i = upper F μ ρ ω y j) :
    Coalesce (upper F μ ρ ω x) (upper F μ ρ ω y) := by
  refine ⟨i, j, fun n => ?_⟩
  have e1 := congrFun (upper_suffix hreg x i) n
  have e2 := congrFun (upper_suffix hreg y j) n
  rw [← e1, ← e2, h]

end AhlbergHoffman.R418.Trap
