/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.FiniteSquareAvoidanceAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedFamily
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.NoLineOfSlope
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsIsBigeodesicOfIsGeodesicThrough

/-!
# Finite-square avoidance: assembly

Source: Part I, Section 9 (first step of (9.3a): every fixed finite square is
eventually missed by every Geo(b, z), z → S_f).

If a finite set `S` were met by geodesics `Geo(b_j, z_j)` with `b_j → ∞` and `z_j → S_f`, then (pigeonhole) one site
`w` is met along a subsequence, and the limit bigeodesic through `w` (`exists_isBigeodesic_of_isGeodesic_through`) has
forward arm `G w`, the prescribed ray (`ae_prescribed_coalescing_family`), which is Busemann-linear to `f`: a line of
slope `f`, excluded by `ae_no_bigeodesic_of_busemannLinearTo`.

* `notMem_support_eventually`: the pathwise argument, given the family and the absence of lines.
* `ae_notMem_support`: the statement of `ae_eventually_notMem_support`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.FiniteSquareAvoidanceAux

/-- **Pathwise avoidance.** Suppose that `G x` is a family of rays Busemann-linear to `f` such that geodesic walks from `x`
to late terminals `z → S_f` begin with the first `i` steps of `G x`, and that no bigeodesic has a forward arm
Busemann-linear to `f`. Then every finite set of sites is eventually missed by all geodesic walks from `b` to `z`, for
`b` outside a finite set and `z → S_f`. -/
theorem notMem_support_eventually (ω : Config) (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f)
    (G : ℤ × ℤ → ℕ → ℤ × ℤ) (hGB : ∀ x, BusemannLinearTo ω (G x) f)
    (hG : ∀ x (i : ℕ), ∀ᶠ z in toContact (contactArc μ f), ∀ p : grid.Walk x z, IsGeodesic ω p →
      ∀ j ≤ i, p.getVert j = G x j)
    (hN : ¬ ∃ q : ℤ → ℤ × ℤ, IsBigeodesic ω q ∧ BusemannLinearTo ω (fun j : ℕ => q j) f)
    (S : Finset (ℤ × ℤ)) :
    ∀ᶠ bz in cofinite ×ˢ toContact (contactArc μ f),
      ∀ p : grid.Walk bz.1 bz.2, IsGeodesic ω p → ∀ w ∈ S, w ∉ p.support := by
  by_contra h
  obtain ⟨b, z, hb, hz, hQ⟩ := exists_seq_of_not_eventually (isCompact_contactArc μ f) (contactArc_nonempty hf)
    (Q := fun b z => ∀ p : grid.Walk b z, IsGeodesic ω p → ∀ w ∈ S, w ∉ p.support) h
  push Not at hQ
  choose p hp w hwS hw using hQ
  -- pigeonhole: a single site `w₀ ∈ S` is visited along a subsequence
  have hpig : ∃ w₀ ∈ S, ∃ᶠ j in atTop, w j = w₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := ((Filter.eventually_all_finset S).2 hcon).exists
    exact hj (w j) (hwS j) rfl
  obtain ⟨w₀, -, hfreq⟩ := hpig
  obtain ⟨φ, hφ, hφw⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hb' : Tendsto (b ∘ φ) atTop cofinite := hb.comp hφ.tendsto_atTop
  have hz'' : Tendsto (z ∘ φ) atTop (toContact (contactArc μ f)) := hz.comp hφ.tendsto_atTop
  have hz' : Tendsto (z ∘ φ) atTop cofinite := hz''.mono_right inf_le_left
  have hw' : ∀ j, w₀ ∈ (p (φ j)).support := fun j => by simpa [hφw j] using hw (φ j)
  obtain ⟨q, hq, -, hqm⟩ := exists_isBigeodesic_of_isGeodesic_through ω w₀ (b ∘ φ) (z ∘ φ) hb' hz'
    (fun j => p (φ j)) (fun j => hp (φ j)) hw'
  refine hN ⟨q, hq, ?_⟩
  -- the forward arm of `q` is `G w₀`
  have key : ∀ m : ℕ, q m = G w₀ m := by
    intro m
    have h1 := hz''.eventually (hG w₀ m)
    obtain ⟨j, hj1, hj2⟩ := ((hqm m).and_eventually h1).exists
    have hgeo := isGeodesic_dropUntil (hp (φ j)) (hw' j)
    have := hj2 _ hgeo m le_rfl
    rw [← (hj1 m le_rfl).1]
    exact this
  have hfun : (fun j : ℕ => q j) = G w₀ := funext key
  rw [hfun]
  exact hGB w₀

/-- **Finite-square avoidance** (the statement of `ae_eventually_notMem_support`). -/
theorem ae_notMem_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∀ S : Finset (ℤ × ℤ), ∀ᶠ bz in cofinite ×ˢ toContact (contactArc μ f),
      ∀ p : grid.Walk bz.1 bz.2, IsGeodesic ω p → ∀ w ∈ S, w ∉ p.support := by
  filter_upwards [ae_prescribed_coalescing_family P hP μ hμ f hf,
    ae_no_bigeodesic_of_busemannLinearTo P hP μ hμ f hf] with ω hG hN S
  obtain ⟨G, hG1, -, -, hG4⟩ := hG
  exact notMem_support_eventually ω μ f hf G (fun x => (hG1 x).2.2) hG4 hN S

end AhlbergHoffman.Ordinary.FiniteSquareAvoidanceAux
