-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Bigeo.Providers.NoBigeodesic

/-!
# Theorem 1.1: absence of bigeodesics under A1

Bigeodesic campaign frozen surface theorem (DRAFT). Source: BIGEO-final (`sources/bigeo/proof.tex`)
lines 113–118 (Theorem 1.1), with the model and `T` at 99–101, finite geodesics and bigeodesics at
103, assumption (A1) at 105–109, and the Borel property of the event at 1609. See
`docs/BIGEO-SURFACE.md`.

A bigeodesic is a doubly infinite self-avoiding nearest-neighbour path every finite segment of which
is a finite geodesic (line 103). The frozen A1 predicate `IsBigeodesic ω g` says that `g` is a
nearest-neighbour path all of whose finite segments are geodesics; it does not ask for self-avoidance,
so the event below conjoins `Function.Injective g`. The event is a subset of the configuration space
`Config = [0,∞)^E`, and `MeasurableSet` refers to its product σ-algebra, the uncompleted Borel
σ-algebra `𝓑(Ω)` of the source.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Bigeo

/-- **Theorem 1.1** (BIGEO-final 113–118, absence of bigeodesics). Under A1, the event that a
bigeodesic exists anywhere in `ℤ²` belongs to the Borel σ-algebra and has probability `0`; so its
complement is a single Borel event of probability one on which there is no bigeodesic. -/
theorem no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Bigeo.Providers.NoBigeodesic.no_bigeodesic P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Bigeo
-- FROZEN_ANCHOR_SUFFIX_END
