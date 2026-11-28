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
import AhlbergHoffman.Ordinary.Main.Differentiability
import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBound
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinearAuxGeometry
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinearAuxBusemann
import AhlbergHoffman.R418.Rayb.Busemann

/-!
# All simple rays are Busemann-linear

Source: Part I, Section 7 (2.5 for all simple rays at all roots, (7.6)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **All simple rays are Busemann-linear** (Part I, Section 7.5). Under the broader law, almost surely every
injective ray at every root has a Busemann function asymptotically linear to some supporting form `ρ`, and all its
directions lie in the contact of `ρ`. -/
theorem ae_busemannLinearTo_of_injective_ray (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
      ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ := by
  filter_upwards [ae_differenceBound P hP μ hμ] with ω hdb x g hg hinj
  have hd := Main.differentiableAt_of_broaderLaw P hP μ hμ
  have hesc : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  -- every accumulation direction `u` gives a form `Dμ(u)` to which `B` is asymptotically linear
  have hlin : ∀ u ∈ dir g, Tendsto
      (fun y : ℤ × ℤ => |B 0 y - fderiv ℝ (⇑μ.1) u (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) :=
    fun u hu => RaysLinearAux.tendsto_busemann_sub_fderiv hd hdb hesc hB hu
  obtain ⟨u, hu⟩ := RaysLinearAux.dir_nonempty hesc
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa using hu.1
  refine ⟨fderiv ℝ (⇑μ.1) u, RaysLinearAux.isSupporting_fderiv μ hu0 (hd u hu0), ⟨B, hB, hlin u hu⟩,
    fun u' hu' => ?_⟩
  -- two accumulation directions give the same form (testing the two axes)
  have hu'0 : u' ≠ 0 := by
    rintro rfl
    simpa using hu'.1
  have hsame : fderiv ℝ (⇑μ.1) u' = fderiv ℝ (⇑μ.1) u := by
    refine RaysLinearAux.eq_of_tendsto_lattice _ _ ?_
    have hsum := (hlin u' hu').add (hlin u hu)
    rw [add_zero] at hsum
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
    rw [← add_div]
    gcongr
    calc |fderiv ℝ (⇑μ.1) u' (toPlane y) - fderiv ℝ (⇑μ.1) u (toPlane y)|
        = |(B 0 y - fderiv ℝ (⇑μ.1) u (toPlane y)) - (B 0 y - fderiv ℝ (⇑μ.1) u' (toPlane y))| := by
          congr 1
          ring
      _ ≤ |B 0 y - fderiv ℝ (⇑μ.1) u (toPlane y)| + |B 0 y - fderiv ℝ (⇑μ.1) u' (toPlane y)| :=
          abs_sub _ _
      _ = |B 0 y - fderiv ℝ (⇑μ.1) u' (toPlane y)| + |B 0 y - fderiv ℝ (⇑μ.1) u (toPlane y)| :=
          add_comm _ _
  refine ⟨hu'.1, ?_⟩
  rw [← hsame]
  exact (RaysLinearAux.fderiv_apply_self μ hu'0 (hd u' hu'0)).symm

end AhlbergHoffman.Ordinary
