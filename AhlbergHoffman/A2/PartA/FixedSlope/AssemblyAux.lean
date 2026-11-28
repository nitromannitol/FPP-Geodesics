/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.GeometryAux
public import AhlbergHoffman.A2.PartA.FixedSlope.BirkhoffAux
public import AhlbergHoffman.A2.PartA.FixedSlope.GoodIndicesAux
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAux
public import AhlbergHoffman.A2.PartA.FixedSlope.DriftAux
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAux
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxSetup
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxDrift
public import AhlbergHoffman.A2.PartA.FixedSlope.IdentificationAux
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Core.Wedge

/-!
# Fixed-slope uniqueness: assembly conditional on prefix convergence

The fixed-slope uniqueness theorem from the other steps of its proof and an explicit
hypothesis stating prefix convergence of the restricted minimizers.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem ae_fixed_slope_unique_of_prefix_convergence
    (h11 : ∀ {ω : Config}, IsMetricConfig ω → fixedNoTies ω →
      ∀ (n : Z2), n ∈ eightNormals → ∀ (a : Z2) (p : ℤ → fixedHalfPlane n a),
      fixedBoundaryParam n a p → ∀ (G : Z2 → ℕ → Z2),
      (∀ x : Z2, Tendsto (fun k => normalCoord n (G x k)) atTop atTop) →
      (∀ y : Z2, (ancestors G y).Finite) →
      (∀ b : ℤ, (∃ i < b, fixedGood G p i) ∧ (∃ j > b, fixedGood G p j)) →
      ∀ (R : ℤ → ℕ → fixedHalfPlane n a),
      (∀ i : ℤ, R i 0 = p i ∧ fixedRestrictedRay ω (fixedHalfPlane n a) (R i) ∧
        Coalesce (fixedUnderlying (R i)) (G 0) ∧
        (fixedGood G p i → fixedUnderlying (R i) = G (p i : Z2))) →
      ∀ (BG : fixedHalfPlane n a → fixedHalfPlane n a → ℝ),
      (∀ i : ℤ, fixedRestrictedLimits ω (fixedHalfPlane n a) (R i) BG) →
      ∀ (g : ℕ → fixedHalfPlane n a), IsRay ω (fixedUnderlying g) →
      Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop →
      ¬ Coalesce (fixedUnderlying g) (G 0) →
      ∀ (Bg : fixedHalfPlane n a → fixedHalfPlane n a → ℝ),
      fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg →
      (∀ i j : ℤ, Bg (p i) (p j) = BG (p i) (p j)) →
      ∀ i : ℤ, fixedPrefixConverges ω (fixedHalfPlane n a) (p i) (R i) g)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, BusemannLinearTo ω (G ω v) r ∧
      ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G ω v := by
  classical
  obtain ⟨μ, hμ, -, -⟩ := AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨n, hn, hpos, ⟨κ, hκ, hgap⟩, -, -⟩ := exists_fixed_halfPlane_setup P hP μ hμ hG
  have hsupp : IsSupporting μ r := isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hties : ∀ᵐ ω ∂P, fixedNoTies ω := by
    filter_upwards [AhlbergHoffman.A2.ae_walkCost_ne_of_hasNoTies hP.noTies] with ω hω
    intro x y q r' hq hr' heq
    by_contra hne
    exact hω x y q r' hq hr' hne heq
  have hshape : ∀ᵐ ω ∂P, R418.UniformShape μ ω := ae_uniformShape_of_assumptionA2 P hP hμ
  have hfwd := eq_ae_fixed_forward P hP μ hμ r n hpos
  have hlinG : ∀ᵐ ω ∂P, ∀ x, BusemannLinearTo ω (G ω x) r := ae_busemannLinearTo_all_roots hG
  have hforward : ∀ᵐ ω ∂P, ∀ x : Z2,
      Tendsto (fun k => normalCoord n (G ω x k)) atTop atTop := by
    filter_upwards [hfwd, hG.1.2.1, hlinG] with ω h1 h2 h3 x
    exact h1 x (G ω x) (h2 x) (h3 x)
  have hfin := ae_finite_ancestors P hP hG.1
  have hprefix : ∀ (a : Z2) (p : ℤ → fixedHalfPlane n a), fixedBoundaryParam n a p →
      ∀ᵐ ω ∂P, ∀ g : ℕ → fixedHalfPlane n a,
        IsRay ω (fixedUnderlying g) → BusemannLinearTo ω (fixedUnderlying g) r →
        ¬ Coalesce (fixedUnderlying g) (G ω 0) →
        ∀ i : ℤ, ∃ R : ℕ → fixedHalfPlane n a,
          R 0 = p i ∧ fixedRestrictedRay ω (fixedHalfPlane n a) R ∧
          Coalesce (fixedUnderlying R) (G ω 0) ∧
          fixedPrefixConverges ω (fixedHalfPlane n a) (p i) R g := by
    intro a p hp
    obtain ⟨R, B, -, -, -, hRev⟩ :=
      exists_fixed_restricted_canonical_rays P hP hG.1 n hn a p hp hforward
    obtain ⟨-, m, hm, hbirk⟩ := fixed_restricted_birkhoff P hP n hn a p hp
    have hS : ∀ᵐ ω ∂P, ∃ m' : ℝ, Tendsto (fun j : ℤ =>
        (fixedBoundarySum (fun k =>
          (fixedRestrictedTime ω (fixedHalfPlane n a) (p k) (p (k + 1))).toReal) j - m' * j) /
          |(j : ℝ)|) cofinite (𝓝 0) := by
      filter_upwards [hbirk] with ω h
      exact ⟨m ω, h.2.1⟩
    have hgood := ae_fixed_good_indices P hP hG.1 n hn a p hp hforward
    have heqAE := ae_fixed_restricted_boundary_eq P hP μ hμ hG n hn hpos a p hp
    filter_upwards [hmetric, hties, hS, hshape, hforward, hfin, hgood, heqAE, hRev, hfwd]
      with ω hω hti hSω hsh hfw hfinω hgoodω heqω hRω hfwω g hg hlin hnc i
    have hbound := fixed_boundary_sum_bound hω hti n hn a p
    obtain ⟨Bg, hBg, -⟩ := fixed_restricted_drift hω μ hsh r hsupp n hn hpos κ hκ hgap a p hp _
      hbound hSω g hg hlin
    have hgf : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop :=
      hfwω (fixedUnderlying g 0) (fixedUnderlying g) ⟨rfl, hg⟩ hlin
    have hRi : ∀ i : ℤ, R ω i 0 = p i ∧ fixedRestrictedRay ω (fixedHalfPlane n a) (R ω i) ∧
        Coalesce (fixedUnderlying (R ω i)) (G ω 0) ∧
        (fixedGood (G ω) p i → fixedUnderlying (R ω i) = G ω (p i : Z2)) :=
      fun i => ⟨(hRω i).1, (hRω i).2.1, (hRω i).2.2.1, (hRω i).2.2.2.1⟩
    have heq := heqω g hg hlin Bg hBg (R ω 0) (hRi 0).2.1 (hRi 0).2.2.1 (B ω)
      (hRω 0).2.2.2.2.1
    have hconv := h11 hω hti n hn a p hp (G ω) hfw hfinω hgoodω (R ω) hRi (B ω)
      (fun i => (hRω i).2.2.2.2.1) g hg hgf hnc Bg hBg (fun i j => heq i j)
    exact ⟨R ω i, (hRi i).1, (hRi i).2.1, (hRi i).2.2.1, hconv i⟩
  have hid := ae_fixed_coalesce_of_restricted_prefixes P hP μ hμ hG n hn hpos hprefix
  filter_upwards [hmetric, hid, hlinG, hG.1.2.1] with ω hω hidω hlin hGray v
  exact ⟨hlin v, fun g hg hl => AhlbergHoffman.A2.eq_of_coalesce_of_mem_rays hω hg (hGray v)
    (hidω v g hg hl)⟩

end AhlbergHoffman.A2.PartA
