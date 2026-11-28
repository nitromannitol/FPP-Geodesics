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
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.CalibratedContact
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SmoothOrCorner
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.RayMemPrefixLimit
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Helpers for all-ray linearity with extreme slopes

Deterministic ingredients of `ae_rays_busemannLinear_extreme` (Part III, Sections 4.3 and 5.1):

* a ray with a linear Busemann asymptote `ρ` has every direction in the contact arc of `ρ`
  (the Busemann function is a dominated additive cocycle calibrating the ray, and the shape holds);
* the unique supporting form at a differentiability point is tangent, hence extreme;
* the deterministic argument on the common event: pick an accumulation direction of the ray; a smooth
  one gives the asymptote, a corner one puts the ray in one of the two endpoint families.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A ray with a linear Busemann asymptote `ρ` has all its directions in the contact arc of `ρ`, on the
rooted shape event. -/
theorem linearExtreme_dir_subset_contactArc {μ : PlaneNorm} {ω : Config} (hω : IsShapeConfig μ ω)
    {y : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω y) {ρ : Plane →L[ℝ] ℝ}
    (hρ : BusemannLinearTo ω g ρ) : dir g ⊆ contactArc μ ρ := by
  obtain ⟨B, hB, hlin⟩ := hρ
  exact Faces.dir_subset_contactArc_of_calibrates μ ω hω B (isCocycle_of_isBusemann hB)
    (isDominated_of_isBusemann hB) ρ hlin y g hg
    (fun i k hik => R418.isBusemann_calibration hB hg.2 hik)

/-- The unique supporting form at a differentiability point of `∂B` is a tangent form. -/
theorem linearExtreme_isTangent_of_supportSet_eq {μ : PlaneNorm} {p : Plane} {r : Plane →L[ℝ] ℝ}
    (hp : μ.1 p = 1) (hr : supportSet μ p = {r}) : IsTangent μ r := by
  have hrm : r ∈ supportSet μ p := by rw [hr]; exact rfl
  obtain ⟨⟨p', hp'1, hrp', hle⟩, hrp⟩ := hrm
  refine ⟨p, hp, hrp, hle, fun σ hσ => ?_⟩
  have hσm : σ ∈ supportSet μ p := ⟨⟨p, hp, hσ.1, hσ.2⟩, hσ.1⟩
  rw [hr] at hσm
  exact hσm

/-- The deterministic argument of all-ray linearity: on the rooted shape event, with the smooth-direction
linearity and the corner families of every corner direction, every ray has an extreme linear asymptote
whose contact arc contains every direction of the ray. -/
theorem linearExtreme_of_events {μ : PlaneNorm} {ω : Config} (hω : IsShapeConfig μ ω)
    (hsmooth : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ u ∈ dir g, ∀ r : Plane →L[ℝ] ℝ,
      supportSet μ ((μ.1 u)⁻¹ • u) = {r} → BusemannLinearTo ω g r)
    (hcorner : ∀ u : Plane, IsCornerDirection μ u →
      ∃ (r₁ r₂ : Plane →L[ℝ] ℝ) (G₁ G₂ : ℤ × ℤ → ℕ → ℤ × ℤ),
        (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ = {r₁, r₂} ∧
        (∀ x : ℤ × ℤ, prefixLimitSet ω x {u} = {G₁ x, G₂ x}) ∧
        (∀ x : ℤ × ℤ, BusemannLinearTo ω (G₁ x) r₁) ∧ ∀ x : ℤ × ℤ, BusemannLinearTo ω (G₂ x) r₂) :
    ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃ ρ ∈ extremeSlopes μ,
      BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ := by
  intro y g hg
  obtain ⟨⟨u, hu⟩, -, -⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hω.1 hg
  rcases isSmoothDirection_or_isCornerDirection μ u hu.1 with hs | hc
  · obtain ⟨hμp, r, hr⟩ := hs.2
    have hlin : BusemannLinearTo ω g r := hsmooth y g hg u hu r hr
    exact ⟨r, mem_extremeSlopes_of_isTangent μ r
      (linearExtreme_isTangent_of_supportSet_eq hμp hr), hlin,
      linearExtreme_dir_subset_contactArc hω hg hlin⟩
  · obtain ⟨r₁, r₂, G₁, G₂, hext, hD, hl₁, hl₂⟩ := hcorner u hc
    have hmem : g ∈ prefixLimitSet ω y {u} := ray_mem_prefixLimitSet ω hω.1 y g hg u hu
    rw [hD y] at hmem
    have hp : μ.1 ((μ.1 u)⁻¹ • u) = 1 := hc.2.1
    have hsub := extremePoints_supportSet_subset μ _ hp
    rcases hmem with h1 | h2
    · have hlin : BusemannLinearTo ω g r₁ := by rw [h1]; exact hl₁ y
      exact ⟨r₁, hsub (by rw [hext]; exact Or.inl rfl), hlin,
        linearExtreme_dir_subset_contactArc hω hg hlin⟩
    · have hlin : BusemannLinearTo ω g r₂ := by rw [h2]; exact hl₂ y
      exact ⟨r₂, hsub (by rw [hext]; exact Or.inr rfl), hlin,
        linearExtreme_dir_subset_contactArc hω hg hlin⟩

end AhlbergHoffman.A2.Prescribed
