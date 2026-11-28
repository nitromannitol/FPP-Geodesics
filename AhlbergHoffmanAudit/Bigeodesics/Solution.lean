/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.Bigeodesics.SolutionDefs
public import AhlbergHoffman.Release.Law
public import AhlbergHoffman.Bigeo.Surface.Main.NoBigeodesic

/-!
# Solution: no bigeodesics under A1

The theorem of the bigeodesics challenge, proved from the library. The definitions are an exact
copy of the challenge's, in the module `SolutionDefs`; the lemmas of `Bridge` identify each of them
with the corresponding definition of the library.

* The lattice, the edges, the configurations, the independence clause, walk costs, passage times
  and geodesics coincide by definition with the library's (`AhlbergHoffman.grid`,
  `AhlbergHoffman.Edge`, `AhlbergHoffman.Config`, `AhlbergHoffman.IsIIDWeights`,
  `AhlbergHoffman.walkCost`, `AhlbergHoffman.passageTime`, `AhlbergHoffman.IsGeodesic`).
* The walks along a path, the one-sided geodesic paths and the bigeodesics agree with
  `AhlbergHoffman.raySegment`, `AhlbergHoffman.IsRay` and `AhlbergHoffman.IsBigeodesic`.
* (A1) on a probability law `P` is the library's `AhlbergHoffman.AssumptionA1 P`: the moment
  clause is stated for four independent copies of `F`, and under independence it is the moment of
  the minimum of the four weights at the origin (`AhlbergHoffman.Release.lintegral_sq_minEdge`).

With these, the theorem is the library's `AhlbergHoffman.Bigeo.no_bigeodesic`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffmanBigeo

namespace Bridge

/-- The lattice is the library's. -/
theorem grid_eq : grid = AhlbergHoffman.grid := rfl

/-- The edges are the library's. -/
theorem edge_eq : Edge = AhlbergHoffman.Edge := rfl

/-- The configurations are the library's. -/
theorem config_eq : Config = AhlbergHoffman.Config := rfl

/-- The independence clause is the library's. -/
theorem isIIDWeights_iff (P : Measure Config) (F : Measure ℝ≥0) :
    IsIIDWeights P F ↔ AhlbergHoffman.IsIIDWeights P F := Iff.rfl

/-- Walk costs are the library's. -/
theorem walkCost_eq (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p = AhlbergHoffman.walkCost ω p := rfl

/-- Passage times are the library's. -/
theorem passageTime_eq (ω : Config) (u v : ℤ × ℤ) :
    passageTime ω u v = AhlbergHoffman.passageTime ω u v := rfl

/-- Finite geodesics are the library's. -/
theorem isGeodesic_iff (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    IsGeodesic ω p ↔ AhlbergHoffman.IsGeodesic ω p := Iff.rfl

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

/-- (A1) on a probability law `P` of the configuration is the library's assumption A1. -/
theorem assumptionA1_iff (P : Measure Config) [hP : IsProbabilityMeasure P] :
    AssumptionA1 P ↔ AhlbergHoffman.AssumptionA1 P :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hiid ↦ and_congr_right fun _ ↦
    have h := @AhlbergHoffman.Release.lintegral_sq_minEdge P _ hP hiid
    ⟨fun hmom ↦ h.trans_lt hmom, fun hmom ↦ h.symm.trans_lt hmom⟩

end Bridge

/-! ## The theorem -/

/-- **No bigeodesics under A1**, from the library's `AhlbergHoffman.Bigeo.no_bigeodesic`. -/
theorem no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 := by
  have hprob : IsProbabilityMeasure P := ‹_›
  rw [Bridge.isBigeodesic_eq]
  exact @AhlbergHoffman.Bigeo.no_bigeodesic P hprob ((Bridge.assumptionA1_iff P).1 hP)

end AhlbergHoffmanBigeo
