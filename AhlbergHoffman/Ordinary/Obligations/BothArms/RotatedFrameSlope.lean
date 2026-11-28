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
public import AhlbergHoffman.R418.Metric.Symmetry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.RotatedFrameSlopeAuxGeometry

/-!
# Some quarter-turn frame gives a positive second coefficient

Source: Part I, Sections 8 and 11 (use a signed permutation of the axes in which the supporting form has positive second coefficient; count the finitely many frames).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Some quarter-turn frame gives a positive second coefficient** (Part I, Sections 8 and 11). Let `μ` be invariant under the
quarter turn, `ρ` a supporting form and `q` a path whose forward arm has a Busemann function asymptotically linear to `ρ`.
For one of the four rotations `σ_k` of the grid, the relabelled configuration `ω ∘ σ_k.mapEdgeSet` has the image path
`σ_k⁻¹ ∘ q` with Busemann function asymptotically linear to a supporting form with positive second coefficient. -/
theorem exists_rotation_with_positive_slope (ω : Config) (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 !₂[-x 1, x 0] = μ.1 x) (σs : Fin 4 → (grid ≃g grid))
    (hσs : σs = ![SimpleGraph.Iso.refl, R418.rotIso, R418.rotIso.trans R418.rotIso, R418.rotIso.trans (R418.rotIso.trans R418.rotIso)]) (q : ℤ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ)
    (hlin : BusemannLinearTo ω (fun j : ℕ => q j) ρ) :
    ∃ k : Fin 4, ∃ ρ' : Plane →L[ℝ] ℝ, IsSupporting μ ρ' ∧ 0 < ρ' (!₂[0, 1]) ∧
      BusemannLinearTo (ω ∘ (σs k).mapEdgeSet) (fun j : ℕ => (σs k).symm (q j)) ρ' := by
  subst hσs
  obtain ⟨p, -, hp, -⟩ := id hρ
  obtain ⟨k, hk⟩ := RotatedFrameSlopeAux.exists_frame_pos hp
  refine ⟨k, ρ.comp (RotatedFrameSlopeAux.frameCLM k),
    RotatedFrameSlopeAux.isSupporting_comp hρ _ (RotatedFrameSlopeAux.shapeNorm_frameCLM hrot k)
      (RotatedFrameSlopeAux.frameCLM_surjective k), hk, ?_⟩
  exact RotatedFrameSlopeAux.busemannLinearTo_comp ω (RotatedFrameSlopeAux.frameIso k)
    (RotatedFrameSlopeAux.frameIso_zero k) _ (RotatedFrameSlopeAux.toPlane_frameIso k)
    (RotatedFrameSlopeAux.norm_frameCLM k) _ ρ hlin

end AhlbergHoffman.Ordinary
