/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Meas.Rays
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Measurable canonical Busemann values (step 1 of `exceptional_countable_cover`)

For a measurable family `G` of rays, `canonBusemann G x y ω` is the limit of `T(x, G ω 0 k) - T(y, G ω 0 k)`;
it is measurable in `ω` and equals the Busemann function of the ray `G ω 0` whenever that exists.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

/-- The canonical Busemann value `β(x, y)(ω)` of the ray `G ω 0`. -/
noncomputable def canonBusemann (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x y : ℤ × ℤ) (ω : Config) : ℝ :=
  limUnder atTop fun k => (passageTime ω x (G ω 0 k) : ℝ) - passageTime ω y (G ω 0 k)

theorem measurable_canonBusemann (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ x n, Measurable fun ω => G ω x n) (x y : ℤ × ℤ) :
    Measurable (canonBusemann G x y) := by
  have h : ∀ (z : ℤ × ℤ) (k : ℕ), Measurable fun ω : Config => (passageTime ω z (G ω 0 k) : ℝ) :=
    fun z k => measurable_two_coords (fun ω a b => (passageTime ω a b : ℝ))
      (fun a b => Shape.measurable_passageTime_real a b) measurable_id measurable_const (hG 0 k)
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun k ω => (passageTime ω x (G ω 0 k) : ℝ) - passageTime ω y (G ω 0 k))
    fun k => ((h x k).sub (h y k)).stronglyMeasurable).measurable

theorem canonBusemann_eq {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (G ω 0) B) (x y : ℤ × ℤ) :
    canonBusemann G x y ω = B x y :=
  (hB x y).limUnder_eq

end AhlbergHoffman.Bigeo.Part1
