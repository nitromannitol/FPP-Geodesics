-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Extension.Providers.NoBigeodesicA2

/-!
# Theorem 1.1 of A2B-final: no bigeodesic under A2

A2 extension (A2-B) frozen root (DRAFT). Source: A2B-final (`sources/a2b/proof.tex`) lines 99–104,
Theorem 1.1 (`thm:main`): "Under displayed Assumption A2, `P(there exists a bigeodesic in ℤ²) = 0`",
proved at lines 762–822. Definitions: line 64 (the model `Ω = [0,∞)^E` with its product Borel
σ-algebra `𝓕₀`, passage times `T_ω`), line 66 (a bigeodesic is a doubly infinite simple
nearest-neighbour path of distinct vertices every finite segment of which minimizes `T_ω`) and lines
68–96 (Assumption A2, `P` a probability measure on `(Ω, 𝓕₀)`). See `docs/A2B-SURFACE.md`.

The frozen A1 predicate `IsBigeodesic ω g` says that `g : ℤ → ℤ²` is a nearest-neighbour path all of
whose finite segments are geodesics; it does not ask for distinct vertices, so the event conjoins
`Function.Injective g`. The event is a subset of the configuration space `Config = [0,∞)^E`, and
`MeasurableSet` refers to its product σ-algebra, the uncompleted Borel σ-algebra `𝓕₀` of the source.
The statement has the form of the A1 root `AhlbergHoffman.Bigeo.no_bigeodesic`, with A2 in place of A1.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem 1.1** (A2B-final 99–104, absence of bigeodesics under A2). Under Assumption A2, the event
that a bigeodesic exists anywhere in `ℤ²` belongs to the Borel σ-algebra and has probability `0`. -/
theorem no_bigeodesic_a2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Extension.Providers.NoBigeodesicA2.no_bigeodesic_a2 P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
