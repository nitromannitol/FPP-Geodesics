/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.RayMemPrefixLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.PrefixLimitNonempty
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.PrefixLimitDirections

/-!
# Deterministic helpers for fixed-slope uniqueness

Pointwise ingredients of `fixed_slope_uniqueness_extreme` (Part III, Section 5.2):

* monotonicity of `D_x(U)` in `U`;
* a ray with a smooth accumulation direction in a compact set `K ∋ v` of smooth directions equals the
  unique element of `D_x({v})`;
* the unique element of `D_x({v})` lies in `D_x({u})` when `u` is a limit of smooth directions `w n` for
  which `D_x({v, w n})` is a singleton;
* two members of `D_x({u})` at a corner `u` with the same linear slope coincide.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- `D_x(U)` is monotone in the nonempty set `U`. -/
theorem fixedSlopeAux_prefixLimitSet_mono {ω : Config} {x : ℤ × ℤ} {U U' : Set Plane}
    (hU : U.Nonempty) (h : U ⊆ U') : prefixLimitSet ω x U ⊆ prefixLimitSet ω x U' := by
  intro g hg
  rw [mem_prefixLimitSet_iff] at hg ⊢
  intro m j
  obtain ⟨z, hz, p, hp, hlen, hag⟩ := hg m j
  refine ⟨z, ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩, p, hp, hlen, hag⟩
  exact Metric.infDist_le_infDist_of_subset h hU

/-- A ray from `x` having a direction `u` in a compact set `K ∋ v` equals the unique element `c` of
`D_x({v})`, when `D_x(K)` is a singleton. -/
theorem fixedSlopeAux_eq_of_smooth {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {v : Plane}
    {K : Set Plane} (hvK : v ∈ K) {c d : ℕ → ℤ × ℤ} (hc : prefixLimitSet ω x {v} = {c})
    (hd : prefixLimitSet ω x K = {d}) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {u : Plane}
    (hu : u ∈ dir g) (huK : u ∈ K) : g = c := by
  have h1 : g ∈ prefixLimitSet ω x K :=
    fixedSlopeAux_prefixLimitSet_mono (singleton_nonempty u) (singleton_subset_iff.2 huK)
      (ray_mem_prefixLimitSet ω hω x g hg u hu)
  have h2 : c ∈ prefixLimitSet ω x K :=
    fixedSlopeAux_prefixLimitSet_mono (singleton_nonempty v) (singleton_subset_iff.2 hvK)
      (by rw [hc]; exact rfl)
  rw [hd] at h1 h2
  exact (mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm

/-- If `D_x({v}) = {c}` and `D_x({v, w n})` is a singleton for every `n`, where the unit vectors `w n`
tend to `u`, then `c ∈ D_x({u})`. -/
theorem fixedSlopeAux_mem_of_directions {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {v u : Plane} {w : ℕ → Plane} {c : ℕ → ℤ × ℤ} {F : ℕ → ℕ → ℤ × ℤ}
    (hw1 : ∀ n, ‖w n‖ = 1) (hwu : Tendsto w atTop (𝓝 u)) (hc : prefixLimitSet ω x {v} = {c})
    (hF : ∀ n, prefixLimitSet ω x {v, w n} = {F n}) : c ∈ prefixLimitSet ω x {u} := by
  refine mem_prefixLimitSet_of_tendsto_directions ω x w u hwu c fun n => ?_
  obtain ⟨h, hh⟩ := prefixLimitSet_nonempty ω hω {w n} isCompact_singleton (singleton_nonempty _)
    (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hw1 n) x
  have h1 : h ∈ prefixLimitSet ω x {v, w n} :=
    fixedSlopeAux_prefixLimitSet_mono (singleton_nonempty _)
      (singleton_subset_iff.2 (Or.inr rfl)) hh
  have h2 : c ∈ prefixLimitSet ω x {v, w n} :=
    fixedSlopeAux_prefixLimitSet_mono (singleton_nonempty v)
      (singleton_subset_iff.2 (Or.inl rfl)) (by rw [hc]; exact rfl)
  rw [hF n] at h1 h2
  rw [(mem_singleton_iff.1 h2).trans (mem_singleton_iff.1 h1).symm]
  exact hh

/-- At a corner direction `u` with `D_x({u}) = {G₁ x, G₂ x}` and `G₁ x`, `G₂ x` linear to `r₁ ≠ r₂`, two
members of `D_x({u})` whose Busemann functions are linear to the same form `r` are equal. -/
theorem fixedSlopeAux_corner_unique {ω : Config} {u : Plane} {r r₁ r₂ : Plane →L[ℝ] ℝ}
    {G₁ G₂ : ℤ × ℤ → ℕ → ℤ × ℤ} (hne : r₁ ≠ r₂)
    (hD : ∀ x, prefixLimitSet ω x {u} = {G₁ x, G₂ x})
    (hl₁ : ∀ x, BusemannLinearTo ω (G₁ x) r₁) (hl₂ : ∀ x, BusemannLinearTo ω (G₂ x) r₂)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ prefixLimitSet ω x {u})
    (hb : b ∈ prefixLimitSet ω x {u}) (hla : BusemannLinearTo ω a r)
    (hlb : BusemannLinearTo ω b r) : a = b := by
  rw [hD x] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · rw [mem_singleton_iff] at hb
    subst hb
    exact absurd ((busemannLinearTo_unique ω _ _ _ (hl₁ x) hla).trans
      (busemannLinearTo_unique ω _ _ _ hlb (hl₂ x))) hne
  · rw [mem_singleton_iff] at ha
    subst ha
    exact absurd ((busemannLinearTo_unique ω _ _ _ (hl₁ x) hlb).trans
      (busemannLinearTo_unique ω _ _ _ hla (hl₂ x))) hne
  · rw [mem_singleton_iff] at ha hb
    rw [ha, hb]

end AhlbergHoffman.A2.Prescribed
