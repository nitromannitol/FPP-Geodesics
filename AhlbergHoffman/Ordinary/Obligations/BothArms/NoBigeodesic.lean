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
import AhlbergHoffman.Infra.Shape.Theorem
import AhlbergHoffman.R418.Metric.Symmetry
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
import AhlbergHoffman.Ordinary.Obligations.BothArms.LatticeSymmetryTransport
import AhlbergHoffman.Ordinary.Obligations.BothArms.RotatedFrameSlope
import AhlbergHoffman.Ordinary.Obligations.BothArms.NoLineOfPositiveSlope

/-!
# No bigeodesic under A1

Source: Part I, Section 13 (Section 13: no bigeodesic anywhere under A1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **No bigeodesic under A1** (Part I, Section 13). Under A1 the event that some injective bigeodesic exists has
probability zero. -/
theorem measure_exists_injective_isBigeodesic_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 := by
  obtain ⟨μ, hμ⟩ := Shape.exists_isShapeNorm P hP
  have hlin := ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ
  have hnull := measure_exists_isBigeodesic_pos_slope_eq_zero P hP μ hμ
  obtain ⟨F, hF1, hiid, -, -⟩ := hP
  have hrot := R418.shapeNorm_rot hiid hμ
  -- the four quarter-turn frames
  obtain ⟨σs, hσs⟩ : ∃ σs : Fin 4 → (grid ≃g grid), σs = ![SimpleGraph.Iso.refl, R418.rotIso,
      R418.rotIso.trans R418.rotIso, R418.rotIso.trans (R418.rotIso.trans R418.rotIso)] := ⟨_, rfl⟩
  set E : Set Config := {ω : Config | ∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧
      ∃ f : Plane →L[ℝ] ℝ, IsSupporting μ f ∧ 0 < f (!₂[0, 1]) ∧
        BusemannLinearTo ω (fun j : ℕ => q j) f}
  -- each frame preserves the law, so the preimage of the null event `E` is null
  have hpre : ∀ k : Fin 4, P ((fun ω : Config => ω ∘ (σs k).mapEdgeSet) ⁻¹' E) = 0 := fun k =>
    (measurePreserving_comp_mapEdgeSet P F hiid (σs k)).1.quasiMeasurePreserving.preimage_null hnull
  refine measure_mono_null ?_ (measure_union_null (ae_iff.1 hlin) (measure_iUnion_null hpre))
  rintro ω ⟨g, hinj, hbig⟩
  by_cases hω : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
      ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ
  · right
    -- the forward arm of `g` is an injective ray, hence Busemann-linear to a supporting form
    have hray : (fun j : ℕ => g j) ∈ rays ω (g 0) := ⟨rfl, by simpa using hbig 0⟩
    obtain ⟨ρ, hρ, hρlin, -⟩ := hω (g 0) _ hray (hinj.comp Nat.cast_injective)
    -- in some quarter-turn frame the form has a positive second coefficient
    obtain ⟨k, ρ', hρ', hpos, hlin'⟩ :=
      exists_rotation_with_positive_slope ω μ hrot σs hσs g ρ hρ hρlin
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    refine ⟨fun i => (σs k).symm (g i), (σs k).symm.injective.comp hinj, ?_, ρ', hρ', hpos, hlin'⟩
    rw [(measurePreserving_comp_mapEdgeSet P F hiid (σs k)).2.2.2]
    simpa using hbig
  · left
    exact hω

end AhlbergHoffman.Ordinary
