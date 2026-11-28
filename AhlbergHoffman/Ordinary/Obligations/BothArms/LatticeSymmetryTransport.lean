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
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LatticeSymmetryTransportAuxGeometry

/-!
# Lattice symmetries act on configurations

Source: Part I, Sections 2, 8 and 11 ('reverse signs and count the finitely many frames': a signed permutation of the axes is a lattice symmetry of the configuration).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Lattice symmetries act on configurations** (Part I, Sections 8 and 11). For i.i.d. weights and an automorphism `σ` of
the grid, relabelling the edges by `σ` preserves the law of the configuration, and passage times, geodesic walks and
bigeodesics of the relabelled configuration are those of the original at the `σ`-images. -/
theorem measurePreserving_comp_mapEdgeSet (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (σ : grid ≃g grid) :
    MeasurePreserving (fun ω : Config => ω ∘ σ.mapEdgeSet) P P ∧
      (∀ (ω : Config) (x y : ℤ × ℤ), passageTime (ω ∘ σ.mapEdgeSet) x y = passageTime ω (σ x) (σ y)) ∧
      (∀ (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v),
        IsGeodesic (ω ∘ σ.mapEdgeSet) p ↔ IsGeodesic ω (p.map σ.toHom)) ∧
      ∀ (ω : Config) (q : ℤ → ℤ × ℤ),
        IsBigeodesic (ω ∘ σ.mapEdgeSet) q ↔ IsBigeodesic ω (fun i => σ (q i)) := by
  refine ⟨?_, fun ω x y => ?_, fun ω u v p => ?_, fun ω q => ?_⟩
  · simpa only [coe_compEquiv] using measurePreserving_compEquiv hPF.1 hPF.2 σ.mapEdgeSet
  · exact LatticeSymmetryTransportAux.passageTime_comp_mapEdgeSet ω σ x y
  · exact LatticeSymmetryTransportAux.isGeodesic_comp_mapEdgeSet_iff ω σ p
  · exact forall_congr' fun i =>
      LatticeSymmetryTransportAux.isRay_comp_mapEdgeSet_iff ω σ (fun k : ℕ => q (i + k))

end AhlbergHoffman.Ordinary
