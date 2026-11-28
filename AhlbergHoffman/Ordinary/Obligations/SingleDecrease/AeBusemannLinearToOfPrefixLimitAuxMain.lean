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
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.Infra.Convex.Smooth
import AhlbergHoffman.R418.Trap.Walk
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.AeBusemannLinearToOfPrefixLimitAuxGeometry

/-!
# Prefix limits have slope `f`: the pathwise deduction

Source: Part I, Section 9 (the vertices of a prefix limit tend to K by (7.5);
by §7 its slope is f).

For one configuration with unique finite geodesics, the linearity of injective rays and the directions theorem (7.5):
an injective ray from `x` such that all geodesics from `x` to late terminals `z → S_f` begin with its first steps
has all its directions in `S_f` (the terminals `z n` with the `(n+1)`-st vertex `g (n+1)` on a geodesic from `x` to
`z n` have zero excess), hence slope `f` since distinct supporting forms have disjoint contact arcs.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.AeBusemannLinearToOfPrefixLimitAux

open AhlbergHoffman

/-- A vertex of a geodesic walk lies on a geodesic: the excess of passage through it vanishes. -/
theorem passExcess_getVert_eq_zero {ω : Config} {x z : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p) (j : ℕ) :
    passExcess ω (p.getVert j) x z = 0 := by
  have h1 := R418.Trap.isGeodesic_take hp j
  have h2 := R418.Trap.isGeodesic_drop hp j
  have h3 := R418.Trap.walkCost_take_add_drop ω p j
  unfold IsGeodesic at h1 h2 hp
  rw [h1, h2, hp] at h3
  have h4 : (passageTime ω x (p.getVert j) : ℝ) + passageTime ω (p.getVert j) z = passageTime ω x z := by
    exact_mod_cast h3
  unfold passExcess
  linarith

/-- **Directions of a prefix limit** (Part I, Section 9). For a configuration with unique finite geodesics and the
directions theorem (7.5), an injective ray `g` from `x` such that for every depth `i` all geodesics from `x` to
late terminals `z → S_f` begin with the first `i` steps of `g` has all its directions in the contact arc of `f`. -/
theorem dir_subset_contactArc (μ : PlaneNorm) (hd : ∀ u : Plane, u ≠ 0 → DifferentiableAt ℝ μ.1 u)
    (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) (ω : Config)
    (hex : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hdir : ∀ (K : Set Plane) (f : Plane →L[ℝ] ℝ), IsCompact K →
      (∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) →
      ∀ x w z : ℕ → ℤ × ℤ,
        Tendsto (fun n => ‖toPlane (w n - x n)‖) atTop atTop →
        (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * ‖toPlane (w n - x n)‖) →
        Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0) →
        Tendsto z atTop (toContact K) →
        Tendsto (fun n => passExcess ω (w n) (x n) (z n) / ‖toPlane (w n - x n)‖) atTop (𝓝 0) →
        ∀ v : Plane, MapClusterPt v atTop (fun n => unitDir (w n - x n)) → v ∈ contactArc μ f)
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (hinj : Function.Injective g)
    (hpre : ∀ i : ℕ, ∀ᶠ z in toContact (contactArc μ f), ∀ p : grid.Walk x z, IsGeodesic ω p →
      ∀ j : ℕ, j ≤ i → p.getVert j = g j) :
    dir g ⊆ contactArc μ f := by
  have hKc : IsCompact (contactArc μ f) := Convex.isCompact_contactArc (μ := μ.1) f
  obtain ⟨u₀, hu₀⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  -- `μ` has the derivative `f` at every point of the contact arc
  have hderiv : ∀ u ∈ contactArc μ f, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simpa using hu.1
    have hs := Convex.isSupportAt_of_mem_contactArc (μ := μ.1) hf hu
    refine ⟨hu.1, ?_⟩
    rw [hs.eq_fderiv μ.2 (hd u hu0)]
    exact (hd u hu0).hasFDerivAt
  -- terminals `z n → S_f` whose geodesics from `x` follow `g` for `n + 1` steps
  obtain ⟨z, hz, hznorm, hzp⟩ := exists_seq_toContact hKc hu₀ hu₀.1
    (fun n z => ∀ p : grid.Walk x z, IsGeodesic ω p → ∀ j : ℕ, j ≤ n + 1 → p.getVert j = g j)
    (fun n => hpre (n + 1))
  -- the `(n+1)`-st vertex of `g` lies on a geodesic from `x` to `z n`
  have hexc : ∀ n : ℕ, passExcess ω (g (n + 1)) x (z n) = 0 := fun n => by
    obtain ⟨p, hp⟩ := (hex x (z n)).exists
    have h := passExcess_getVert_eq_zero hp (n + 1)
    rwa [hzp n p hp (n + 1) le_rfl] at h
  intro v hv
  refine hdir (contactArc μ f) f hKc hderiv (fun _ => x) (fun n => g (n + 1)) z
    (tendsto_norm_succ_sub hinj x) (exists_norm_le_mul hinj hg.1) ?_ hz ?_ v
    (mapClusterPt_unitDir_succ_sub hinj x hv)
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono hznorm tendsto_natCast_atTop_atTop)
  · refine tendsto_const_nhds.congr fun n => ?_
    simp only [hexc n, zero_div]

/-- **Prefix limits have slope `f`** (Part I, Section 9). In the setting of `dir_subset_contactArc`, if moreover
every injective ray is Busemann-linear to a supporting form whose contact arc contains its directions, the ray is
Busemann-linear to `f`. -/
theorem busemannLinearTo_of_prefix (μ : PlaneNorm) (hd : ∀ u : Plane, u ≠ 0 → DifferentiableAt ℝ μ.1 u)
    (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) (ω : Config)
    (hex : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hlin : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
      ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    (hdir : ∀ (K : Set Plane) (f : Plane →L[ℝ] ℝ), IsCompact K →
      (∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) →
      ∀ x w z : ℕ → ℤ × ℤ,
        Tendsto (fun n => ‖toPlane (w n - x n)‖) atTop atTop →
        (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * ‖toPlane (w n - x n)‖) →
        Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0) →
        Tendsto z atTop (toContact K) →
        Tendsto (fun n => passExcess ω (w n) (x n) (z n) / ‖toPlane (w n - x n)‖) atTop (𝓝 0) →
        ∀ v : Plane, MapClusterPt v atTop (fun n => unitDir (w n - x n)) → v ∈ contactArc μ f)
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (hinj : Function.Injective g)
    (hpre : ∀ i : ℕ, ∀ᶠ z in toContact (contactArc μ f), ∀ p : grid.Walk x z, IsGeodesic ω p →
      ∀ j : ℕ, j ≤ i → p.getVert j = g j) :
    BusemannLinearTo ω g f := by
  have hsub := dir_subset_contactArc μ hd f hf ω hex hdir x g hg hinj hpre
  obtain ⟨ρ, hρ, hB, hdirρ⟩ := hlin x g hg hinj
  have hρf : ρ = f := by
    by_contra hne
    obtain ⟨u, hu⟩ := dir_nonempty_of_injective hinj
    exact Set.disjoint_left.1 (Convex.disjoint_contactArc (μ := μ.1) μ.2 hd hρ hf hne) (hdirρ hu) (hsub hu)
  rwa [hρf] at hB

end AhlbergHoffman.Ordinary.AeBusemannLinearToOfPrefixLimitAux
