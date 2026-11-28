/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv
public import AhlbergHoffman.Ordinary.Obligations.Contact.SignedFrameTransportAuxGeometry

/-!
# Transport of the almost sure convergence of differences along a lattice symmetry

Probabilistic part of the reduction of (8.4) to the standard frame (Part I, Sections 2 and 8): relabelling the edges of
the grid by an automorphism `σ` preserves an i.i.d. law and replaces the passage time `T(x, z)` by `T(σ x, σ z)`, so
the almost sure convergence of `T(x, z) - T(y, z)` as `z → contactArc μ (f ∘ L)` for the relabelled environment is the
almost sure convergence for the original environment as `z → contactArc μ f`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.SignedFrameTransportAux

/-- Passage times of the relabelled configuration `ω ∘ σ.mapEdgeSet` are passage times between the `σ`-images. -/
theorem passageTime_comp_mapEdgeSet (σ : grid ≃g grid) (ω : Config) (x y : ℤ × ℤ) :
    passageTime (ω ∘ σ.mapEdgeSet) x y = passageTime ω (σ x) (σ y) :=
  Bridge.iInf_dartWeightSum_map σ (ωG := ω ∘ σ.mapEdgeSet) (ωH := ω) (fun _ => rfl) x y

/-- Relabelling the edges by an automorphism of the grid preserves an i.i.d. law. -/
theorem measurePreserving_comp_mapEdgeSet {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (σ : grid ≃g grid) :
    MeasurePreserving (fun ω : Config => ω ∘ σ.mapEdgeSet) P P := by
  simpa using measurePreserving_compEquiv hPF.1 hPF.2 σ.mapEdgeSet

/-- **Transport of the convergence of differences.** If, almost surely, the differences `T(x, z) - T(y, z)` converge
at every pair as `z → contactArc μ (f ∘ L)`, then they converge almost surely as `z → contactArc μ f`. -/
theorem ae_exists_tendsto_of_pull {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (Fr : Frame) {μ : PlaneNorm} (hμ : ∀ x, μ.1 (Fr.L x) = μ.1 x)
    (f : Plane →L[ℝ] ℝ)
    (h : ∀ᵐ ω ∂P, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ x y : ℤ × ℤ,
      Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
        (toContact (contactArc μ (Fr.pull f))) (𝓝 (B x y))) :
    ∀ᵐ ω ∂P, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ x y : ℤ × ℤ,
      Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
        (toContact (contactArc μ f)) (𝓝 (B x y)) := by
  have hmp := measurePreserving_comp_mapEdgeSet hPF Fr.σ
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with ω hω
  obtain ⟨B, hB⟩ := hω
  refine ⟨fun x y => B (Fr.σ.symm x) (Fr.σ.symm y), fun x y => ?_⟩
  have h1 := (hB (Fr.σ.symm x) (Fr.σ.symm y)).comp (Fr.tendsto_σ_symm_toContact hμ f)
  refine h1.congr fun z => ?_
  simp only [Function.comp_apply, passageTime_comp_mapEdgeSet, RelIso.apply_symm_apply]

end AhlbergHoffman.Ordinary.SignedFrameTransportAux
