/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Inputs.InjectiveRays
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedFamily
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.NoLineOfSlope
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedDirectionAuxGeometry

/-!
# Theorem 2.2 under A1

Source: Part I, Section 9 (2.2 for every unit u under A1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Theorem 2.2 under A1** (Part I, Section 9). For every unit vector `u`, almost surely there are no two
vertex-disjoint rays having `u` as a direction and no bigeodesic having `u` as a direction. -/
theorem ae_no_disjoint_rays_no_bigeodesic_of_mem_dir (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (Set.range g) (Set.range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g) := by
  -- the shape norm; every point of the sphere is a point of differentiability
  obtain ⟨μ, hμ⟩ := Shape.exists_isShapeNorm P hP
  have hd := Main.differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hdu : DifferentiableAt ℝ μ.1 u := hd u hu0
  -- the deterministic slope `f = Dμ(u)`
  have hf : IsSupporting μ (fderiv ℝ μ.1 u) := PrescribedDirectionAux.isSupporting_fderiv μ hu0 hdu
  filter_upwards [ae_injective_of_isRay_of_isBigeodesic P hP,
    ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ,
    ae_prescribed_coalescing_family P hP μ hμ (fderiv ℝ μ.1 u) hf,
    ae_no_bigeodesic_of_busemannLinearTo P hP μ hμ (fderiv ℝ μ.1 u) hf]
    with ω hinj hlin hfam hnol
  obtain ⟨G, -, hG2, hG3, -⟩ := hfam
  -- a ray with direction `u` has slope `f = Dμ(u)`
  have hslope : ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x → u ∈ dir g →
      BusemannLinearTo ω g (fderiv ℝ μ.1 u) := by
    intro x g hg hug
    obtain ⟨ρ, hρ, hB, hsub⟩ := hlin x g hg (hinj.1 g hg.2)
    have hρf : ρ = fderiv ℝ μ.1 u :=
      PrescribedDirectionAux.eq_fderiv_of_mem_contactArc hρ (hsub hug) hdu
    rwa [hρf] at hB
  refine ⟨?_, ?_⟩
  · -- two rays of slope `f` coalesce, so they are not vertex-disjoint
    rintro ⟨x, y, g, h, hg, hh, hdisj, hug, huh⟩
    have hgG : g = G x := hG2 x g hg (hslope x g hg hug)
    have hhG : h = G y := hG2 y h hh (hslope y h hh huh)
    obtain ⟨m, n, hmn⟩ := hG3 x y
    have := hmn 0
    rw [add_zero, add_zero] at this
    exact Set.disjoint_left.1 hdisj ⟨m, by rw [hgG]⟩ ⟨n, by rw [hhG, ← this]⟩
  · -- a bigeodesic with direction `u` has an arm of slope `f`, excluded by `A1-NOLINE`
    have key : ∀ q : ℤ → ℤ × ℤ, IsBigeodesic ω q → u ∈ dir (fun j : ℕ => q j) → False := by
      intro q hq huq
      exact hnol ⟨q, hq, hslope (q 0) _ (PrescribedDirectionAux.forward_mem_rays hq) huq⟩
    rintro ⟨q, hq, huq⟩
    rcases PrescribedDirectionAux.dir_forward_or_backward huq with h | h
    · exact key q hq h
    · exact key (fun j : ℤ => q (-j)) (PrescribedDirectionAux.isBigeodesic_neg hq) h

end AhlbergHoffman.Ordinary
