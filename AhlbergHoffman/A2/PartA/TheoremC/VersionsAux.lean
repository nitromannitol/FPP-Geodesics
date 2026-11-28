/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.A2.PartA.Obligations.Compare

/-!
# Independence of the canonical versions

An almost sure property of the rays strictly between two canonical endpoints does not depend on the
chosen versions of the canonical families.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem theoremC_ae_property_of_versions
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb Ha Hb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hHa : IsCanonicalFamily P Ha a) (hHb : IsCanonicalFamily P Hb b)
    (F : Config → (ℕ → ℤ × ℤ) → Prop) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → F ω g) ↔
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ha ω x) g (Hb ω x) → F ω g) := by
  have h1 := ae_eq_of_isCanonicalFamily P hP hGa hHa
  have h2 := ae_eq_of_isCanonicalFamily P hP hGb hHb
  constructor
  · intro h
    filter_upwards [h, h1, h2] with ω hω e1 e2 x g hg he
    exact hω x g hg (by rw [e1 x, e2 x]; exact he)
  · intro h
    filter_upwards [h, h1, h2] with ω hω e1 e2 x g hg he
    exact hω x g hg (by rw [← e1 x, ← e2 x]; exact he)

end AhlbergHoffman.A2.PartA
