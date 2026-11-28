/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Smooth
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Corner
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SmoothOrCorner
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtremeAux
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlopeAux

/-!
# The two cases of fixed-slope uniqueness

Almost sure pairwise uniqueness of the rays linear to `r` (Part III, Section 5.2), in the two
cases of the contact arc of `r`: a single corner direction, and an arc containing a smooth direction
whose smooth directions are covered by countably many compact sets.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Corner case.** If the contact arc of `r` is a single corner direction, then almost surely any two
rays from the same root whose Busemann functions are linear to `r` coincide. -/
theorem fixedSlopeAux_unique_corner (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ) (u₀ : Plane)
    (hu₀ : IsCornerDirection μ u₀) (hcontact : contactArc μ r = {u₀}) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ g' ∈ rays ω x,
      BusemannLinearTo ω g r → BusemannLinearTo ω g' r → g = g' := by
  obtain ⟨r₁, r₂, G₁, G₂, hne, -, hG₁, hG₂, hev⟩ := exclusion_corner P hP μ hμ u₀ hu₀
  filter_upwards [ae_isShapeConfig P hP hμ, hev, isCanonicalFamily_busemannLinearTo P G₁ r₁ hG₁,
    isCanonicalFamily_busemannLinearTo P G₂ r₂ hG₂] with ω hS hevω hl₁ hl₂
  intro x g hg g' hg' hl hl'
  have hmem : ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g ∈ prefixLimitSet ω x {u₀} := by
    intro g hg hlg
    obtain ⟨⟨u, hu⟩, -, -⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hS.1 hg
    have h := linearExtreme_dir_subset_contactArc hS hg hlg hu
    rw [hcontact, mem_singleton_iff] at h
    subst h
    exact ray_mem_prefixLimitSet ω hS.1 x g hg _ hu
  exact fixedSlopeAux_corner_unique hne hevω.1 hl₁ hl₂ (hmem g hg hl) (hmem g' hg' hl') hl hl'

/-- **Smooth case.** If `v ∈ S_r` is a smooth direction, the compact sets `K j ∋ v` of smooth directions
with common unique supporting form `r` cover the smooth directions of `S_r`, and each nonsmooth direction
of `S_r` is a limit of smooth directions with supporting form `r`, then almost surely every ray linear to
`r` is the unique element of `D_x({v})`, at every root `x`. -/
theorem fixedSlopeAux_unique_smooth (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ) (v : Plane)
    (K : ℕ → Set Plane) (hvs : IsSmoothDirection μ v)
    (hK : ∀ j, IsCompact (K j) ∧ v ∈ K j ∧ ∀ u ∈ K j, IsSmoothDirection μ u ∧
      supportSet μ ((μ.1 u)⁻¹ • u) = {r})
    (hcov : ∀ u ∈ contactArc μ r, IsSmoothDirection μ u → ∃ j, u ∈ K j)
    (hns : ∀ u ∈ contactArc μ r, ¬ IsSmoothDirection μ u → ∃ w : ℕ → Plane,
      (∀ n, IsSmoothDirection μ (w n) ∧ supportSet μ ((μ.1 (w n))⁻¹ • w n) = {r}) ∧
        Tendsto w atTop (𝓝 u)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ g' ∈ rays ω x,
      BusemannLinearTo ω g r → BusemannLinearTo ω g' r → g = g' := by
  have hsv : supportSet μ ((μ.1 v)⁻¹ • v) = {r} := ((hK 0).2.2 v (hK 0).2.1).2
  -- the family for `{v}`
  obtain ⟨Gv, hGv, hevv⟩ := exclusion_smooth P hP μ hμ {v} isCompact_singleton
    (singleton_nonempty v) r (fun u hu => by
      rw [mem_singleton_iff.1 hu]
      exact ⟨hvs, hsv⟩)
  -- the families for the compact sets `K j`
  choose GK hGK hevK using fun j => exclusion_smooth P hP μ hμ (K j) (hK j).1
    ⟨v, (hK j).2.1⟩ r (fun u hu => (hK j).2.2 u hu)
  -- the corner directions in the contact arc
  let S0 : Set Plane := {u | u ∈ contactArc μ r ∧ ¬ IsSmoothDirection μ u}
  have hS0c : ∀ u ∈ S0, IsCornerDirection μ u := fun u hu =>
    (isSmoothDirection_or_isCornerDirection μ u hu.1.1).resolve_left hu.2
  have hS0count : S0.Countable := (countable_setOf_isCornerDirection μ).mono hS0c
  have : Countable S0 := hS0count.to_subtype
  choose r₁ r₂ G₁ G₂ hcorner using fun u : S0 => exclusion_corner P hP μ hμ u.1 (hS0c u.1 u.2)
  choose w hw using fun u : S0 => hns u.1 u.2.1 u.2.2
  -- the families for `{v, w u n}`
  choose F hF hevF using fun (u : S0) (n : ℕ) => exclusion_smooth P hP μ hμ {v, w u n}
    (Set.toFinite _).isCompact ⟨v, Or.inl rfl⟩ r (fun z hz => by
      rcases hz with rfl | hz
      · exact ⟨hvs, hsv⟩
      · rw [mem_singleton_iff.1 hz]
        exact (hw u).1 n)
  -- the almost sure events
  have hevK' : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ x : ℤ × ℤ, prefixLimitSet ω x (K j) = {GK j ω x} := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hevK j] with ω h using h.1
  have hevF' : ∀ᵐ ω ∂P, ∀ (u : S0) (n : ℕ) (x : ℤ × ℤ),
      prefixLimitSet ω x {v, w u n} = {F u n ω x} := by
    rw [ae_all_iff]
    intro u
    rw [ae_all_iff]
    intro n
    filter_upwards [hevF u n] with ω h using h.1
  have hevC : ∀ᵐ ω ∂P, ∀ u : S0,
      (∀ x : ℤ × ℤ, prefixLimitSet ω x {u.1} = {G₁ u ω x, G₂ u ω x}) ∧
        (∀ x : ℤ × ℤ, BusemannLinearTo ω (G₁ u ω x) (r₁ u)) ∧
        ∀ x : ℤ × ℤ, BusemannLinearTo ω (G₂ u ω x) (r₂ u) := by
    rw [ae_all_iff]
    intro u
    obtain ⟨-, -, h1, h2, hae⟩ := hcorner u
    filter_upwards [hae, isCanonicalFamily_busemannLinearTo P (G₁ u) (r₁ u) h1,
      isCanonicalFamily_busemannLinearTo P (G₂ u) (r₂ u) h2] with ω hω hl₁ hl₂
    exact ⟨hω.1, hl₁, hl₂⟩
  filter_upwards [ae_isShapeConfig P hP hμ, hevv, isCanonicalFamily_busemannLinearTo P Gv r hGv,
    hevK', hevF', hevC] with ω hS hvω hlv hKω hFω hCω
  -- every ray linear to `r` is the unique element of `D_x({v})`
  have hunique : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g = Gv ω x := by
    intro x g hg hl
    obtain ⟨⟨u, hu⟩, -, -⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hS.1 hg
    have huc : u ∈ contactArc μ r := linearExtreme_dir_subset_contactArc hS hg hl hu
    by_cases hus : IsSmoothDirection μ u
    · obtain ⟨j, hj⟩ := hcov u huc hus
      exact fixedSlopeAux_eq_of_smooth hS.1 (hK j).2.1 (hvω.1 x) (hKω j x) hg hu hj
    · obtain ⟨hD, hl₁, hl₂⟩ := hCω ⟨u, huc, hus⟩
      obtain ⟨hne, -⟩ := hcorner ⟨u, huc, hus⟩
      have hcm : Gv ω x ∈ prefixLimitSet ω x {u} :=
        fixedSlopeAux_mem_of_directions hS.1 (fun n => ((hw ⟨u, huc, hus⟩).1 n).1.1)
          (hw ⟨u, huc, hus⟩).2 (hvω.1 x) (fun n => hFω ⟨u, huc, hus⟩ n x)
      exact fixedSlopeAux_corner_unique hne (hD) (hl₁) (hl₂)
        (ray_mem_prefixLimitSet ω hS.1 x g hg u hu) hcm hl (hlv x)
  intro x g hg g' hg' hl hl'
  rw [hunique x g hg hl, hunique x g' hg' hl']

end AhlbergHoffman.A2.Prescribed
