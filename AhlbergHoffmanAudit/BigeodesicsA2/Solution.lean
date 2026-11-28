/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.BigeodesicsA2.SolutionDefs
public import AhlbergHoffman.A2.Extension.Surface.NoBigeodesicA2

/-!
# Solution: no bigeodesics under A2

The theorem of the BigeodesicsA2 challenge, proved from the library. The definitions are an exact
copy of the challenge's, in the module `SolutionDefs`; the lemmas of `Bridge` identify each of them
with the corresponding definition of the library.

* The lattice, the edges, the configurations, walk costs, passage times and geodesics coincide by
  definition with the library's (`AhlbergHoffman.grid`, `AhlbergHoffman.Edge`,
  `AhlbergHoffman.Config`, `AhlbergHoffman.walkCost`, `AhlbergHoffman.passageTime`,
  `AhlbergHoffman.IsGeodesic`).
* The walks along a path, the one-sided geodesic paths and the bigeodesics agree with
  `AhlbergHoffman.raySegment`, `AhlbergHoffman.IsRay` and `AhlbergHoffman.IsBigeodesic`.
* The shifts, the configuration maps of the quarter turn and the reflection, the time constant and
  the clauses of A2 coincide with the library's (`AhlbergHoffman.A2.latticeShift`,
  `AhlbergHoffman.A2.AssumptionA2`, ...) by definition, so A2 is the library's assumption.

With these, the theorem is the library's `AhlbergHoffman.A2.no_bigeodesic_a2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanA2

namespace Bridge

/-- The walks along a path agree with the library's. -/
theorem raySegment_eq (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    ∀ n : ℕ, raySegment g hg i n = AhlbergHoffman.raySegment g hg i n
  | 0 => rfl
  | n + 1 => by
    show (raySegment g hg i n).concat (hg (i + n)) =
      (AhlbergHoffman.raySegment g hg i n).concat (hg (i + n))
    rw [raySegment_eq g hg i n]
    rfl

/-- One-sided geodesic paths are the library's rays. -/
theorem isRay_iff (ω : Config) (g : ℕ → ℤ × ℤ) : IsRay ω g ↔ AhlbergHoffman.IsRay ω g :=
  exists_congr fun hg ↦ forall₂_congr fun i n ↦ by
    rw [raySegment_eq]
    exact Iff.rfl

/-- Bigeodesics are the library's. -/
theorem isBigeodesic_eq :
    (IsBigeodesic : Config → (ℤ → ℤ × ℤ) → Prop) = AhlbergHoffman.IsBigeodesic :=
  funext₂ fun ω _ ↦ propext (forall_congr' fun _ ↦ isRay_iff ω _)

/-- The shifts are the library's. -/
theorem latticeShift_eq : latticeShift = AhlbergHoffman.A2.latticeShift := rfl

/-- The configuration maps of the quarter turn and the reflection are the library's. -/
theorem rotateConfig_eq : rotateConfig = AhlbergHoffman.A2.rotateConfig := rfl

theorem reflectConfig_eq : reflectConfig = AhlbergHoffman.A2.reflectConfig := rfl

/-- Assumption A2 is the library's. -/
theorem assumptionA2 {P : Measure Config} (hP : AssumptionA2 P) :
    AhlbergHoffman.A2.AssumptionA2 P :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2⟩

end Bridge

/-! ## The theorem -/

/-- **No bigeodesics under A2**, from the library's `AhlbergHoffman.A2.no_bigeodesic_a2`. -/
theorem no_bigeodesic_a2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 := by
  rw [Bridge.isBigeodesic_eq]
  exact @AhlbergHoffman.A2.no_bigeodesic_a2 P ‹_› (Bridge.assumptionA2 hP)

end AhlbergHoffmanA2
