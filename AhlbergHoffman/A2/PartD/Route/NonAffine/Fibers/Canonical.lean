/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.Compare

/-!
# A canonical end in a closed slope gap is an endpoint
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

theorem eq_or_eq_of_canonical_endsIcc (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gr : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) {r : Plane →L[ℝ] ℝ} (hGr : IsCanonicalFamily P Gr r)
    (hpos : P {ω | EndsIcc (Ga ω 0) (Gb ω 0) (Gr ω 0)} ≠ 0) : r = a ∨ r = b := by
  by_contra hn
  have hra : r ≠ a := fun h => hn (Or.inl h)
  have hrb : r ≠ b := fun h => hn (Or.inr h)
  have hempty : ∀ᵐ ω ∂P, ¬ EndsIcc (Ga ω 0) (Gb ω 0) (Gr ω 0) := by
    filter_upwards [PartA.ae_not_coalesce_of_slopes_ne hGr hGa hra,
      PartA.ae_not_coalesce_of_slopes_ne hGr hGb hrb,
      PartA.ae_endsCCW_iff_slopeCCW P hP hGa hGr hGb] with ω ha hb hc hi
    rcases hi with hi | hi | hi
    · exact ha 0 0 hi
    · exact hb 0 0 hi
    · exact hab.2.2.2 r ⟨Gr, hGr⟩ ((hc 0).1 hi)
  exact hpos (by simpa only [not_not] using ae_iff.1 hempty)

end AhlbergHoffman.A2.PartD
