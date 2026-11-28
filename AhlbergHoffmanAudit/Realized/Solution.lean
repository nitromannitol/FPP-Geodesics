/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.Realized.SolutionDefs
public import AhlbergHoffman.Release
public import AhlbergHoffman.Statements.Main.Ah26
public import AhlbergHoffman.Statements.Main.RealizedEq
public import AhlbergHoffman.Statements.Main.UniqueAtSupport

/-!
# Solution: the supporting functionals realized by geodesic rays under A1

The theorems of the realized challenge, proved from the library. The definitions are an exact copy
of the challenge's, in the module `SolutionDefs`. The lattice, the weights, passage times,
geodesics, rays, Busemann functions, supporting and tangent functionals and the realized functionals
coincide by definition with the library's (`AhlbergHoffman.grid`, `AhlbergHoffman.passageTime`,
...), so the library's theorems apply to them directly.

* `weightLaw F` is the library's product law: its weights are independent with law `F`
  (`AhlbergHoffman.Release.isIIDWeights_infinitePi`), it is the only such law
  (`AhlbergHoffman.Release.eq_infinitePi_of_isIIDWeights`), and A1 on `F` is the library's
  `AssumptionA1` for it (`AhlbergHoffman.Release.assumptionA1_infinitePi`).
* Under A1 the library's shape norm `μ` (`AhlbergHoffman.exists_isShapeNorm`) is the limit of
  `E T(0, ⌊n x⌋) / n` (`AhlbergHoffman.Release.exists_isShapeNorm_tendsto`), so
  `shapeNorm F = μ`.

With these, the theorems are the library's `AhlbergHoffman.ah_2_6`,
`AhlbergHoffman.realized_eq` and `AhlbergHoffman.unique_at_support` for the law `weightLaw F` and
the norm `μ`.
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

/-- For a norm of the library, the realized functionals are the library's. -/
theorem realized_eq_realized (μ : AhlbergHoffman.PlaneNorm) :
    realized (⇑μ.1) = AhlbergHoffman.realized μ :=
  funext fun ω ↦ Set.ext fun _ ↦ and_congr Iff.rfl (by rw [rays_eq]; exact Iff.rfl)

end Bridge

/-! ## The theorems -/

/-- **Theorem 2.6 of Ahlberg and Hoffman**, from the library. -/
theorem ah_2_6 (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∃ C : Set (Plane →L[ℝ] ℝ), C ⊆ {ρ | IsSupporting (shapeNorm F) ρ} ∧ IsClosed C ∧
      {ρ | IsTangent (shapeNorm F) ρ} ⊆ C ∧ (∀ᵐ ω ∂weightLaw F, realized (shapeNorm F) ω = C) ∧
      ∀ ρ ∈ C, weightLaw F {ω | ∃ g ∈ rays ω 0, ∃ h ∈ rays ω 0, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ} = 0 := by
  obtain ⟨μ, hμ, heq⟩ := Bridge.exists_shapeNorm hF
  rw [heq, Bridge.realized_eq_realized, Bridge.rays_eq]
  exact @AhlbergHoffman.ah_2_6 (weightLaw F) (Bridge.isProbabilityMeasure_weightLaw F)
    (Bridge.assumptionA1 hF) μ hμ

/-- **Every supporting functional is realized**, from the library. -/
theorem realized_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∀ᵐ ω ∂weightLaw F, realized (shapeNorm F) ω = {ρ | IsSupporting (shapeNorm F) ρ} := by
  obtain ⟨μ, hμ, heq⟩ := Bridge.exists_shapeNorm hF
  rw [heq, Bridge.realized_eq_realized]
  exact @AhlbergHoffman.realized_eq (weightLaw F) (Bridge.isProbabilityMeasure_weightLaw F)
    (Bridge.assumptionA1 hF) μ hμ

/-- **Uniqueness at a supporting functional**, from the library. -/
theorem unique_at_support (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F)
    (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting (shapeNorm F) ρ) :
    ∀ᵐ ω ∂weightLaw F, ∀ g ∈ rays ω 0, ∀ h ∈ rays ω 0,
      BusemannLinearTo ω g ρ → BusemannLinearTo ω h ρ → g = h := by
  obtain ⟨μ, hμ, heq⟩ := Bridge.exists_shapeNorm hF
  rw [heq] at hρ
  rw [Bridge.rays_eq]
  exact @AhlbergHoffman.unique_at_support (weightLaw F) (Bridge.isProbabilityMeasure_weightLaw F)
    (Bridge.assumptionA1 hF) μ hμ ρ hρ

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
