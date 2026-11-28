/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Bigeo.Part1.RayEventAux
public import AhlbergHoffman.R418.Allrays.Main
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic
public import AhlbergHoffman.Bigeo.Part1.CanonicalTreeAux
public import AhlbergHoffman.Bigeo.Part1.NoEndAux
public import AhlbergHoffman.Bigeo.Part1.ContactContAux

/-!
# Theorems on rays and Busemann functions in the forms needed for bigeodesics

The theorems on rays and the canonical family of rays, in the forms used for bigeodesics. The Lean
development already proves the almost-sure content at every vertex (`R418.Allrays.allrays`,
`R418.Sector.sector`, `differentiableAt_shapeNorm`); here the statements are given in the exact form
needed: Borel events of probability one, directions measured from the root (`dirFrom`), the canonical
family `G_ρ` with its covariance, uniqueness, coalescence and finite ancestry, and the exclusion of
countable label sets. The ray event and the canonical tree conclude the specifications `IsRayEvent` and
`IsCanonicalTree` of `Core/Omega`, from which the event `Ω₀` is built.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

/-- **Unique supporting lines**: under (A1) every boundary point of `B = {μ ≤ 1}` has a unique supporting
line: a unique `ρ ∈ 𝒮` with `ρ(p) = 1`. -/
theorem existsUnique_isSupporting (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (p : Plane) (hp : μ.1 p = 1) :
    ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hdiff := AhlbergHoffman.R418.Deductions.smooth hP hμ p hp0
  obtain ⟨ρ, hρ, huniq⟩ :=
    (AhlbergHoffman.Convex.existsUnique_isSupportAt_iff_differentiableAt (μ := μ.1) μ.2 hp0).2 hdiff
  refine ⟨ρ, ⟨?_, hρ.2.trans hp⟩, fun σ hσ => huniq σ ?_⟩
  · exact AhlbergHoffman.Convex.IsSupportAt.isSupporting μ.2 hp0 hρ
  · obtain ⟨q, hq1, hq2, hq3⟩ := hσ.1
    exact ⟨hq3, by rw [hσ.2, hp]⟩

/-- **Busemann linearity along all rays**: there is an event `Ω_ray` as in `IsRayEvent`: a shift-invariant
Borel event of probability one on which every pair of vertices has a unique finite geodesic and,
simultaneously for every vertex `x` and every ray `g` from `x`, the Busemann limit exists, there is a unique
`ρ_g ∈ 𝒮` with `B_g(0, z) = ρ_g(z) + o(|z|)`, and `Dir(g) ⊆ S_{ρ_g}` (directions measured from `g₀`); moreover
at every vertex every `ρ ∈ 𝒮` is realized by a ray. -/
theorem busemann_all_rays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ Ωray : Set Config, IsRayEvent P μ Ωray := by
  have hsmooth := R418.Deductions.smooth hP hμ
  have hA : ∀ᵐ ω ∂P, ((∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) ∧
      (∀ x : ℤ × ℤ,
        (∀ g ∈ rays ω x, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ) ∧
        ∀ ρ, IsSupporting μ ρ → ∃ g ∈ rays ω x, BusemannLinearTo ω g ρ) ∧
      Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
        cofinite (𝓝 0) := by
    filter_upwards [ae_pos_and_existsUnique_geodesic P hP, R418.Allrays.allrays hP hμ hsmooth, hμ]
      with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨Ω', hm, h1, hinv, hΩ'⟩ := exists_invariant_event hP hA
  refine ⟨Ω', hm, h1, hinv, fun ω hω => ?_⟩
  obtain ⟨⟨hpos, hgeo⟩, hall, hshape⟩ := hΩ' ω hω
  refine ⟨hgeo, fun x g hg => ⟨R418.exists_isBusemann ω hg.2, ?_, ?_⟩, fun x ρ hρ => (hall x).2 ρ hρ⟩
  · obtain ⟨ρ, hρs, hlin, -⟩ := (hall x).1 g hg
    exact ⟨ρ, ⟨hρs, hlin⟩, fun σ hσ =>
      R418.Deductions.eq_of_busemannLinearTo hsmooth hpos hshape hg.2 hσ.2 hlin⟩
  · intro ρ' hρ' hlin'
    obtain ⟨ρ, hρs, hlin, hd⟩ := (hall x).1 g hg
    have := R418.Deductions.eq_of_busemannLinearTo hsmooth hpos hshape hg.2 hlin' hlin
    subst this
    rw [dirFrom_eq_dir (R418.Deductions.tendsto_cofinite_of_isRay hpos hg.2)]
    exact hd

/-- **The canonical coalescing family at a fixed functional**: for each fixed `ρ ∈ 𝒮` there are an event
`Ω_ρ` and a family `G_ρ` as in `IsCanonicalTree`: `Ω_ρ` is a shift-invariant Borel event of probability one
and `G_ρ` a `𝓑(Ω)`-measurable
translation-covariant family (`G_ρ(θ_v ω)(x) = G_ρ(ω)(x + v) - v` for every configuration) such that on `Ω_ρ`:
at every `x`, `G_ρ(x)` is a ray from `x`, the unique ray from `x` linear to `ρ`, and the unique ray from `x` with
`Dir(g) ∩ S_ρ ≠ ∅`; all `G_ρ(x)` coalesce; and every backward ancestor set `{x : z ∈ G_ρ(x)}` is finite.
(Shift invariance of `Ω_ρ` is no restriction: any `Ω_ρ` can be replaced by `⋂_v θ_v^{-1} Ω_ρ`.) -/
theorem canonical_family (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
    ∃ (Ωρ : Set Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalTree P μ ρ Ωρ G := by
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  exact canonicalTree_of_rayEvent P hP μ hμ ρ hρ Ωray hR

/-- **No bigeodesic end at a countable deterministic set of labels**: for any countable deterministic
`D ⊆ 𝒮`, almost surely no bigeodesic has an end whose Busemann function is linear to a member of `D`. -/
theorem ae_no_bigeodesic_end_in (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D : Set (Plane →L[ℝ] ℝ)) (hDc : D.Countable)
    (hDS : ∀ ρ ∈ D, IsSupporting μ ρ) :
    ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g → ∀ ρ ∈ D,
      ¬ BusemannLinearTo ω (upperArm g) ρ ∧ ¬ BusemannLinearTo ω (lowerArm g) ρ := by
  have hall : ∀ ρ ∈ D, ∀ᵐ ω ∂P, ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, BusemannLinearTo ω g ρ → g = G x) ∧
        ∀ z : ℤ × ℤ, {x : ℤ × ℤ | ∃ n, G x n = z}.Finite := by
    intro ρ hρ
    obtain ⟨Ωρ, G, hm, h1, -, -, -, hG⟩ := canonical_family P hP μ hμ ρ (hDS ρ hρ)
    filter_upwards [(mem_ae_iff.2 ((prob_compl_eq_zero_iff hm).2 h1) : ∀ᵐ ω ∂P, ω ∈ Ωρ)] with ω hω
    exact ⟨G ω, fun x g hg hl => (hG ω hω).1 x |>.2.2.1 g hg hl, (hG ω hω).2.2⟩
  filter_upwards [(MeasureTheory.ae_ball_iff hDc).2 hall] with ω hω g hinj hg ρ hρ
  obtain ⟨G, hu, hf⟩ := hω ρ hρ
  refine ⟨fun h => no_upperArm_linear hu hf hinj hg h, fun h => ?_⟩
  exact no_upperArm_linear hu hf (g := fun n => g (-n)) (fun a b hab => by simpa using hinj hab)
    (R418.Sector.isBigeodesic_neg hg) h

/-- **Continuity of the contact sectors**: if `S_ρ = {u}` and `ρ_n → ρ` in `𝒮`, then
`sup_{v ∈ S_{ρ_n}} |v - u| → 0`. -/
theorem contactArc_tendsto_singleton (P : Measure Config) [IsProbabilityMeasure P]
    (_hP : AssumptionA1 P) (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ)
    (_hρ : IsSupporting μ ρ) (u : Plane) (hu : contactArc μ ρ = {u}) :
    ∀ ε > 0, ∃ δ > 0, ∀ ρ' : Plane →L[ℝ] ℝ, IsSupporting μ ρ' → ‖ρ' - ρ‖ < δ →
      ∀ v ∈ contactArc μ ρ', ‖v - u‖ < ε := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := contactArc_singleton_eps μ ρ u hu ε hε
  exact ⟨δ, hδ, fun ρ' _ hd v hv => h ρ' hd v hv⟩

end AhlbergHoffman.Bigeo.Part1
