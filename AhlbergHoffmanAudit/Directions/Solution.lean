/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.Directions.SolutionDefs
public import AhlbergHoffman.Release
public import AhlbergHoffman.Statements.Main.Ah22
public import AhlbergHoffman.Statements.Main.NoDisjointRaysNoBigeodesic

/-!
# Solution: disjoint geodesic rays and bigeodesics in a fixed direction under A1

The theorems of the directions challenge, proved from the library. The definitions are an exact
copy of the challenge's, in the module `SolutionDefs`. The lattice, the weights, passage times,
geodesics, rays, bigeodesics and directions coincide by definition with the library's
(`AhlbergHoffman.grid`, `AhlbergHoffman.passageTime`, ...), so the library's theorems apply to them
directly.

* `weightLaw F` is the library's product law: its weights are independent with law `F`
  (`AhlbergHoffman.Release.isIIDWeights_infinitePi`), it is the only such law
  (`AhlbergHoffman.Release.eq_infinitePi_of_isIIDWeights`), and A1 on `F` is the library's
  `AssumptionA1` for it (`AhlbergHoffman.Release.assumptionA1_infinitePi`).
* Under A1 the library's shape norm `μ` (`AhlbergHoffman.exists_isShapeNorm`) is the limit of
  `E T(0, ⌊n x⌋) / n` (`AhlbergHoffman.Release.exists_isShapeNorm_tendsto`), so
  `shapeNorm F = μ`.

With these, the theorems are the library's `AhlbergHoffman.ah_2_2` and
`AhlbergHoffman.no_disjoint_rays_no_bigeodesic` for the law `weightLaw F` and the norm `μ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanA1

namespace Bridge

/-- The product law of the weights is a probability measure. -/
theorem isProbabilityMeasure_weightLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (weightLaw F) := by
  unfold weightLaw
  infer_instance

/-- A1 on `F` is the library's assumption A1 for the product law. -/
theorem assumptionA1 {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    AhlbergHoffman.AssumptionA1 (weightLaw F) :=
  AhlbergHoffman.Release.assumptionA1_infinitePi F hF.1 hF.2

/-- Under A1, `shapeNorm F` is the library's shape norm. -/
theorem exists_shapeNorm {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∃ μ : AhlbergHoffman.PlaneNorm, AhlbergHoffman.IsShapeNorm (weightLaw F) μ ∧
      shapeNorm F = ⇑μ.1 := by
  obtain ⟨μ, hμ, hlim⟩ := @AhlbergHoffman.Release.exists_isShapeNorm_tendsto (weightLaw F)
    (isProbabilityMeasure_weightLaw F) (assumptionA1 hF)
  exact ⟨μ, hμ, funext fun x ↦ (hlim x).limUnder_eq⟩

/-- The walks along a path agree with the library's. -/
theorem raySegment_eq (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    ∀ n : ℕ, raySegment g hg i n = AhlbergHoffman.raySegment g hg i n
  | 0 => rfl
  | n + 1 => by
    show (raySegment g hg i n).concat (hg (i + n)) =
      (AhlbergHoffman.raySegment g hg i n).concat (hg (i + n))
    rw [raySegment_eq g hg i n]
    rfl

/-- Geodesic rays are the library's. -/
theorem isRay_iff (ω : Config) (g : ℕ → ℤ × ℤ) : IsRay ω g ↔ AhlbergHoffman.IsRay ω g :=
  exists_congr fun hg ↦ forall₂_congr fun i n ↦ by
    rw [raySegment_eq]
    exact Iff.rfl

/-- The sets of geodesic rays are the library's. -/
theorem rays_eq : (rays : Config → ℤ × ℤ → Set (ℕ → ℤ × ℤ)) = AhlbergHoffman.rays :=
  funext₂ fun ω _ ↦ Set.ext fun g ↦ and_congr Iff.rfl (isRay_iff ω g)

/-- Bigeodesics are the library's. -/
theorem isBigeodesic_eq :
    (IsBigeodesic : Config → (ℤ → ℤ × ℤ) → Prop) = AhlbergHoffman.IsBigeodesic :=
  funext₂ fun ω _ ↦ propext (forall_congr' fun _ ↦ isRay_iff ω _)

end Bridge

/-! ## The theorems -/

/-- **Theorem 2.2 of Ahlberg and Hoffman**, from the library. -/
theorem ah_2_2 (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) (u : Plane)
    (hu : ‖u‖ = 1) (hdiff : DifferentiableAt ℝ (shapeNorm F) u) :
    weightLaw F {ω | ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
        Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h} = 0 ∧
      weightLaw F {ω | ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g} = 0 := by
  obtain ⟨μ, hμ, heq⟩ := Bridge.exists_shapeNorm hF
  rw [heq] at hdiff
  rw [Bridge.rays_eq, Bridge.isBigeodesic_eq]
  exact @AhlbergHoffman.ah_2_2 (weightLaw F) (Bridge.isProbabilityMeasure_weightLaw F)
    (Bridge.assumptionA1 hF) μ hμ u hu hdiff

/-- **Theorem 2.2 of Ahlberg and Hoffman in every direction**, from the library. -/
theorem no_disjoint_rays_no_bigeodesic (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : AssumptionA1 F) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂weightLaw F,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g) := by
  rw [Bridge.rays_eq, Bridge.isBigeodesic_eq]
  exact @AhlbergHoffman.no_disjoint_rays_no_bigeodesic (weightLaw F)
    (Bridge.isProbabilityMeasure_weightLaw F) (Bridge.assumptionA1 hF) u hu

/-! ## Companions -/

/-- Under `weightLaw F` the weights are independent, each with law `F`. -/
theorem weightLaw_iid (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    iIndepFun (fun (e : Edge) (ω : Config) => ω e) (weightLaw F) ∧
      ∀ e : Edge, HasLaw (fun ω : Config => ω e) F (weightLaw F) :=
  AhlbergHoffman.Release.isIIDWeights_infinitePi F

/-- `weightLaw F` is the only law of the configuration under which the weights are independent,
each with law `F`. -/
theorem eq_weightLaw {F : Measure ℝ≥0} {P : Measure Config}
    (hind : iIndepFun (fun (e : Edge) (ω : Config) => ω e) P)
    (hlaw : ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P) :
    P = weightLaw F :=
  AhlbergHoffman.Release.eq_infinitePi_of_isIIDWeights ⟨hind, hlaw⟩

/-- Under A1, the limit defining `shapeNorm F x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_integral_passageTime_div (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : AssumptionA1 F) (x : Plane) :
    Tendsto (fun n : ℕ =>
        (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n)
      atTop (𝓝 (shapeNorm F x)) := by
  obtain ⟨μ, -, hlim⟩ := @AhlbergHoffman.Release.exists_isShapeNorm_tendsto (weightLaw F)
    (Bridge.isProbabilityMeasure_weightLaw F) (Bridge.assumptionA1 hF)
  have h := hlim x
  rwa [← h.limUnder_eq] at h

/-- Under A1, the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at `0`. -/
theorem shapeNorm_isNorm (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm F x) ∧ ∀ x, ν x = 0 → x = 0 := by
  obtain ⟨μ, -, heq⟩ := Bridge.exists_shapeNorm hF
  exact ⟨μ.1, fun x ↦ (congrFun heq x).symm, μ.2⟩

/-- **The shape theorem** under A1, from the library. -/
theorem shape_theorem (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∀ᵐ ω ∂weightLaw F, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm F (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ, heq⟩ := Bridge.exists_shapeNorm hF
  rw [heq]
  exact hμ

end AhlbergHoffmanA1
