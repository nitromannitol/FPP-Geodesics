/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Infra.Planar.LineFar
public import AhlbergHoffman.R418.Geometry.Slope
public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints

/-!
# Rotation into a slope cone

Planar fact used for the pocket argument in the crossing system and the contour bigeodesic theorem.

* `dir_eventually_mem`: if `g` tends to infinity and all its cluster directions lie in an open set
  `U`, then `unitDir (g k) ∈ U` eventually (compactness of the unit circle);
* `exists_rotation_slopeCone`: for a unit vector `u` and a neighbourhood `V` of `u` there are a
  quarter-turn power `rot90^[j]` and a slope cone `C` such that every path to infinity
  with `dir g ⊆ {u}` is eventually in `C` after the rotation, and every lattice point whose rotation
  lies in `C` has its direction in `V`.

The proof of the second item uses the lattice frame `turn^[j] std` of `R418.Frame`, whose first
coordinate is positive at `u`, and the chart `chartPoint` of the unit circle by slopes.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman AhlbergHoffman.Planar

/-- A function tending to infinity along a filter, whose normalized values eventually avoid an
open set, has a cluster direction outside that set. -/
lemma coneRot_exists_clusterPt {ι : Type*} {𝓕 : Filter ι} [𝓕.NeBot] {a : ι → ℤ × ℤ}
    (ha : Tendsto a 𝓕 cofinite) {U : Set Plane} (hU : IsOpen U)
    (havoid : ∀ᶠ i in 𝓕, unitDir (a i) ∉ U) :
    ∃ w : Plane, ‖w‖ = 1 ∧ w ∉ U ∧ ClusterPt w (Filter.map (fun i => unitDir (a i)) 𝓕) := by
  have hK : IsCompact (Metric.sphere (0 : Plane) 1 \ U) := (isCompact_sphere _ _).diff hU
  have hne : ∀ᶠ i in 𝓕, a i ≠ 0 := ha.eventually (eventually_cofinite_ne 0)
  have hle : Filter.map (fun i => unitDir (a i)) 𝓕 ≤ 𝓟 (Metric.sphere (0 : Plane) 1 \ U) := by
    rw [le_principal_iff, Filter.mem_map]
    filter_upwards [hne, havoid] with i h1 h2
    exact ⟨by simpa using A2.PartB.Late.norm_unitDir_eq_one h1, h2⟩
  obtain ⟨w, hw, hcl⟩ := hK.exists_clusterPt hle
  exact ⟨w, by simpa using hw.1, hw.2, hcl⟩

/-- If a path tends to infinity and all its cluster directions lie in an open set `U`, its
normalized points are eventually in `U`. -/
theorem dir_eventually_mem {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {U : Set Plane}
    (hU : IsOpen U) (hdir : dir g ⊆ U) : ∀ᶠ k in atTop, unitDir (g k) ∈ U := by
  by_contra hcon
  have hfreq : ∃ᶠ k in atTop, unitDir (g k) ∉ U := Filter.not_eventually.1 hcon
  rw [Filter.frequently_iff_neBot] at hfreq
  have hev : ∀ᶠ k in atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U}, unitDir (g k) ∉ U :=
    eventually_inf_principal.2 (Eventually.of_forall fun k hk => hk)
  obtain ⟨w, hw1, hw2, hcl⟩ := coneRot_exists_clusterPt (hg.mono_left inf_le_left) hU hev
  exact hw2 (hdir ⟨hw1, hcl.mono (Filter.map_mono inf_le_left)⟩)

/-- The quarter-turn frame `turn^[j] std` has lattice map `rot90^[j]`. -/
private lemma coneRot_turnIter_R (j : ℕ) (z : ℤ × ℤ) :
    ((R418.Frame.turn)^[j] R418.Frame.std).R z = (⇑rot90)^[j] z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Some quarter turn puts a unit vector in the open right half-plane of its frame. -/
private lemma coneRot_exists_turn {u : Plane} (hu : ‖u‖ = 1) :
    ∃ j : ℕ, 0 < inner ℝ ((R418.Frame.turn)^[j] R418.Frame.std).e₁ u := by
  have e0 : ∀ u : Plane, inner ℝ R418.Frame.std.e₁ u = u 0 := fun u => by
    simp [R418.Frame.std, Convex.inner_eq]
  have e1 : ∀ u : Plane, inner ℝ (R418.Frame.turn R418.Frame.std).e₁ u = -u 1 := fun u => by
    simp [R418.Frame.turn, R418.Frame.std, Convex.inner_eq]
  have e2 : ∀ u : Plane,
      inner ℝ (R418.Frame.turn (R418.Frame.turn R418.Frame.std)).e₁ u = -u 0 := fun u => by
    simp [R418.Frame.turn, R418.Frame.std, Convex.inner_eq]
  have e3 : ∀ u : Plane,
      inner ℝ (R418.Frame.turn (R418.Frame.turn (R418.Frame.turn R418.Frame.std))).e₁ u =
        u 1 := fun u => by
    simp [R418.Frame.turn, R418.Frame.std, Convex.inner_eq]
  have hsq := Convex.norm_sq_eq u
  rw [hu] at hsq
  rcases lt_trichotomy (u 0) 0 with h | h | h
  · exact ⟨2, by
      show 0 < inner ℝ (R418.Frame.turn (R418.Frame.turn R418.Frame.std)).e₁ u
      rw [e2]; linarith⟩
  · rcases lt_trichotomy (u 1) 0 with h' | h' | h'
    · exact ⟨1, by
        show 0 < inner ℝ (R418.Frame.turn R418.Frame.std).e₁ u
        rw [e1]; linarith⟩
    · rw [h, h'] at hsq; norm_num at hsq
    · exact ⟨3, by
        show 0 < inner ℝ (R418.Frame.turn (R418.Frame.turn (R418.Frame.turn R418.Frame.std))).e₁ u
        rw [e3]; linarith⟩
  · exact ⟨0, by
      show 0 < inner ℝ R418.Frame.std.e₁ u
      rw [e0]; linarith⟩

/-- **Rotation into a slope cone.** For a unit vector `u` and a neighbourhood `V` of `u` there
are a quarter-turn power and a slope cone such that paths to infinity whose only cluster
direction is `u` are eventually in the rotated cone, and every lattice point in the rotated cone
has its direction in `V`. -/
theorem exists_rotation_slopeCone {u : Plane} (hu : ‖u‖ = 1) {V : Set Plane} (hV : V ∈ 𝓝 u) :
    ∃ j : ℕ, ∃ θ₁ θ₂ : ℝ,
      (∀ g : ℕ → ℤ × ℤ, Tendsto g atTop cofinite → dir g ⊆ {u} →
        ∀ᶠ n in atTop, (⇑rot90)^[j] (g n) ∈ slopeCone θ₁ θ₂) ∧
      ∀ z : ℤ × ℤ, (⇑rot90)^[j] z ∈ slopeCone θ₁ θ₂ → unitDir z ∈ V := by
  obtain ⟨j, hj⟩ := coneRot_exists_turn hu
  set F : R418.Frame := (R418.Frame.turn)^[j] R418.Frame.std with hF
  have hR : ∀ z, F.R z = (⇑rot90)^[j] z := coneRot_turnIter_R j
  have hcp : Convex.chartPoint F.e₁ F.e₂ (F.slope u) = u := F.chartPoint_slope hu hj
  have hpre : (Convex.chartPoint F.e₁ F.e₂) ⁻¹' V ∈ 𝓝 (F.slope u) :=
    (Convex.continuous_chartPoint F.orth).continuousAt.preimage_mem_nhds (by rw [hcp]; exact hV)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨j, F.slope u - ε / 2, F.slope u + ε / 2, ?_, ?_⟩
  · intro g hg hdir
    have hD : R418.IsDirectedIn {u} g := by
      refine ⟨hg, ?_⟩
      rw [nhdsSet_singleton]
      intro s hs
      rw [Filter.mem_map]
      have hmem : u ∈ interior s := mem_interior_iff_mem_nhds.2 hs
      have := dir_eventually_mem hg isOpen_interior (hdir.trans (singleton_subset_iff.2 hmem))
      filter_upwards [this] with k hk
      exact (interior_subset hk : unitDir (g k) ∈ s)
    have := F.eventually_mem_slopeCone (C := {u}) (α := F.slope u - ε / 2)
      (β := F.slope u + ε / 2) (by
        rintro u' rfl
        exact ⟨hj, by linarith, by linarith⟩) hD
    simpa only [hR] using this
  · intro z hz
    rw [← hR, F.mem_slopeCone_iff] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h0 : toPlane (0 : ℤ × ℤ) = 0 := by
        ext i
        fin_cases i <;> simp [toPlane]
      rw [h0, inner_zero_right] at h1
      exact lt_irrefl _ h1
    have hn1 : ‖unitDir z‖ = 1 := A2.PartB.Late.norm_unitDir_eq_one hz0
    have hpos : 0 < inner ℝ F.e₁ (unitDir z) := (F.inner_e₁_unitDir_pos_iff hz0).2 h1
    have hz' := F.chartPoint_slope hn1 hpos
    rw [F.slope_unitDir hz0] at hz'
    rw [← hz']
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

end AhlbergHoffman.A2.PartE
