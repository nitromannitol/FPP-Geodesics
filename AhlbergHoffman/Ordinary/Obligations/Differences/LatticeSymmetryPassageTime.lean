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
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv

/-!
# Relabelling the lattice by a symmetry

Source: Part I, Section 7 ("After a signed permutation write a prescribed rational direction as that of q"), Part I, Section 2 (lattice symmetry of the law).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Relabelling the lattice by a symmetry** (Part I, Sections 2 and 7). For i.i.d. weights and a lattice symmetry `σ`
(an additive automorphism of `ℤ²` preserving adjacency), there is a measure-preserving map `φ` of the configuration
space with `T^{φ ω}(x, y) = T^ω(σ x, σ y)` for all sites. -/
theorem exists_measurePreserving_passageTime_eq_of_adj_iff (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (σ : ℤ × ℤ ≃+ ℤ × ℤ)
    (hσ : ∀ x y, grid.Adj (σ x) (σ y) ↔ grid.Adj x y) :
    ∃ φ : Config → Config, MeasurePreserving φ P P ∧
      ∀ (ω : Config) (x y : ℤ × ℤ), passageTime (φ ω) x y = passageTime ω (σ x) (σ y) := by
  let f : grid ≃g grid :=
    { toEquiv := σ.toEquiv
      map_rel_iff' := hσ _ _ }
  let ε : Equiv.Perm Edge := f.mapEdgeSet
  refine ⟨compEquiv ℝ≥0 ε, measurePreserving_compEquiv hPF.1 hPF.2 ε, ?_⟩
  intro ω x y
  rw [coe_compEquiv]
  change passageTime (ω ∘ ε) x y = passageTime ω (f x) (f y)
  exact Bridge.iInf_dartWeightSum_map f (ωG := ω ∘ ε) (ωH := ω)
    (fun _ => rfl) x y

end AhlbergHoffman.Ordinary
