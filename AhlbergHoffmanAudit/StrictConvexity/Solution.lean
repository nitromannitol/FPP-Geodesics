/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.StrictConvexity.SolutionDefs
public import AhlbergHoffman.Release
public import AhlbergHoffman.Strict.Statements.Main.ExistsIsShapeNorm
public import AhlbergHoffman.Strict.Statements.Main.StrictConvexShapeNorm
public import AhlbergHoffman.Strict.Statements.Main.StrictConvexShapeNormOfNoAtoms
public import AhlbergHoffman.Strict.Statements.Interfaces.AssumptionA1OfNoAtomsMoment
public import AhlbergHoffman.Strict.Providers.StageA.AssumptionA1OfNoAtomsMoment
public import AhlbergHoffman.Strict.Percolation.Weights.Levels
public import AhlbergHoffman.Strict.SI.Levels

/-!
# Solution: strict convexity of the limit shape

The theorems of the strict convexity challenge, proved from the library. The definitions are an
exact copy of the challenge's, in the module `SolutionDefs`. The lattice, the weights, passage
times and the essential infimum coincide by definition with the library's (`AhlbergHoffman.grid`,
`AhlbergHoffman.passageTime`, `AhlbergHoffman.Strict.weightEssInf`, ...), so the library's
theorems apply to them directly.

* `weightLaw F` is the library's product law: its weights are independent with law `F`
  (`AhlbergHoffman.Release.isIIDWeights_infinitePi`), and it is the only such law
  (`AhlbergHoffman.Release.eq_infinitePi_of_isIIDWeights`).
* Under (H_p) the minimum of the four weights at the origin has a finite second moment
  (`AhlbergHoffman.Strict.Providers.StageA.lintegral_sq_minEdge_le_moment`). This bounds the second
  moments of `T(0, ⌊n x⌋) / n`, so for any shape norm `μ` the almost sure convergence
  `T(0, ⌊n x⌋) / n → μ(x)` passes to the means, as in `AhlbergHoffman.Release.ShapeLimit` (where
  the same argument is run under A1): `shapeNorm F = μ` (`Bridge.shapeNorm_eq`).
* Under (H_p) and (H_0) a shape norm exists (`AhlbergHoffman.Strict.exists_isShapeNorm`); for a
  law without atoms it exists by A1 (`AhlbergHoffman.Strict.assumptionA1_of_noAtoms_moment`,
  `AhlbergHoffman.exists_isShapeNorm`).

With these, the theorem is the library's `AhlbergHoffman.Strict.strictConvex_shapeNorm`, and its
atomless case is `AhlbergHoffman.Strict.strictConvex_shapeNorm_of_noAtoms`, for the law
`weightLaw F`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanStrict

namespace Bridge

/-- Under (H_p), for any shape norm `μ` of the product law, `E T(0, ⌊n x⌋) / n → μ(x)`. The law
is written in the library's terms, `Measure.infinitePi fun _ ↦ F` on `AhlbergHoffman.Config`,
which is `weightLaw F` by definition. -/
theorem tendsto_integral_passageTime_floorPt_div {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {μ : AhlbergHoffman.PlaneNorm}
    (hμ : AhlbergHoffman.IsShapeNorm (Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F) μ)
    (x : Plane) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (AhlbergHoffman.passageTime ω 0
        (AhlbergHoffman.Release.floorPt ((n : ℝ) • x)) : ℝ)
          ∂(Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F)) / n) atTop
      (𝓝 (μ.1 x)) := by
  have hiid := AhlbergHoffman.Release.isIIDWeights_infinitePi F
  have hmom : ∫⁻ ω, (AhlbergHoffman.Shape.minEdge ω : ℝ≥0∞) ^ 2
      ∂(Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F) < ∞ := by
    apply (AhlbergHoffman.Strict.Providers.StageA.lintegral_sq_minEdge_le_moment
      _ F hiid p hp).trans_lt
    have hden : ENNReal.ofReal (4 * p - 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith only [hp])).ne'
    have hnum : 2 * (∫⁻ t, (t : ℝ≥0∞) ^ p ∂F) ^ 4 < ∞ :=
      ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hMoment)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hnum.ne hden⟩
  have hK : 8 * ((⌈‖x‖⌉₊ + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      (9 ^ 6 * ∫⁻ ω, (AhlbergHoffman.Shape.minEdge ω : ℝ≥0∞) ^ 2
        ∂(Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (ENNReal.mul_ne_top (by norm_num) hmom.ne)
  have h := AhlbergHoffman.Release.tendsto_integral_of_ae_tendsto
    (P := Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F)
    (f := fun n ω ↦ (AhlbergHoffman.passageTime ω 0
      (AhlbergHoffman.Release.floorPt ((n : ℝ) • x)) : ℝ) / n) (c := μ.1 x)
    (fun n ↦ ((AhlbergHoffman.Shape.measurable_passageTime_real _ _).div_const
      _).aestronglyMeasurable) hK
    (AhlbergHoffman.Release.lintegral_sq_passageTime_floorPt_div_le hiid x)
    (AhlbergHoffman.Release.ae_tendsto_passageTime_floorPt_div hμ x)
  exact h.congr fun n ↦ integral_div _ _

/-- Under (H_p), `shapeNorm F` is any shape norm of the product law. -/
theorem shapeNorm_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {μ : AhlbergHoffman.PlaneNorm}
    (hμ : AhlbergHoffman.IsShapeNorm (Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F) μ) :
    shapeNorm F = ⇑μ.1 :=
  funext fun x ↦ (tendsto_integral_passageTime_floorPt_div hp hMoment hμ x).limUnder_eq

/-- Under (H_p) and (H_0), the product law has a shape norm. -/
theorem exists_isShapeNorm {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    ∃ μ : AhlbergHoffman.PlaneNorm,
      AhlbergHoffman.IsShapeNorm (Measure.infinitePi fun _ : AhlbergHoffman.Edge ↦ F) μ :=
  AhlbergHoffman.Strict.exists_isShapeNorm _ F (AhlbergHoffman.Release.isIIDWeights_infinitePi F)
    p hp hMoment hAtom

end Bridge

/-! ## The theorems -/

/-- **Theorem 1 (strict convexity of the limit shape)**, from the library. -/
theorem strictConvex_shapeNorm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    StrictConvex ℝ {x : Plane | shapeNorm F x ≤ 1} := by
  obtain ⟨μ, hμ⟩ := Bridge.exists_isShapeNorm hp hMoment hAtom
  rw [Bridge.shapeNorm_eq hp hMoment hμ]
  exact AhlbergHoffman.Strict.strictConvex_shapeNorm _ F
    (AhlbergHoffman.Release.isIIDWeights_infinitePi F) p hp hMoment hAtom μ hμ

/-- **Theorem 1 for a law without atoms**, from the library. -/
theorem strictConvex_shapeNorm_of_noAtoms (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ x : ℝ≥0, F {x} = 0)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    StrictConvex ℝ {x : Plane | shapeNorm F x ≤ 1} := by
  have hNoAtoms : NullSingletonClass F := ⟨hF⟩
  have hiid := AhlbergHoffman.Release.isIIDWeights_infinitePi F
  obtain ⟨μ, hμ⟩ := AhlbergHoffman.exists_isShapeNorm _
    (AhlbergHoffman.Strict.assumptionA1_of_noAtoms_moment _ F hNoAtoms hiid p hp hMoment)
  rw [Bridge.shapeNorm_eq hp hMoment hμ]
  exact AhlbergHoffman.Strict.strictConvex_shapeNorm_of_noAtoms _ F hNoAtoms hiid p hp hMoment
    μ hμ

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

/-- The essential infimum `a₀` is the least point of the support of `F`, from the library. -/
theorem weightEssInf_spec (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    F (Iio (weightEssInf F)) = 0 ∧ ∀ a : ℝ≥0, weightEssInf F < a → F (Iio a) ≠ 0 :=
  ⟨AhlbergHoffman.Strict.Percolation.measure_Iio_weightEssInf F, fun _ ha h0 ↦
    (not_le_of_gt ha) (le_csSup (AhlbergHoffman.Strict.SI.bddAbove_zero_lower_tails F) h0)⟩

/-- Under (H_p) and (H_0), the limit defining `shapeNorm F x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_integral_passageTime_div (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) (x : Plane) :
    Tendsto (fun n : ℕ =>
        (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n)
      atTop (𝓝 (shapeNorm F x)) := by
  obtain ⟨μ, hμ⟩ := Bridge.exists_isShapeNorm hp hMoment hAtom
  rw [Bridge.shapeNorm_eq hp hMoment hμ]
  exact Bridge.tendsto_integral_passageTime_floorPt_div hp hMoment hμ x

/-- Under (H_p) and (H_0), the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at
`0`. -/
theorem shapeNorm_isNorm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm F x) ∧ ∀ x, ν x = 0 → x = 0 := by
  obtain ⟨μ, hμ⟩ := Bridge.exists_isShapeNorm hp hMoment hAtom
  exact ⟨μ.1, fun x ↦ (congrFun (Bridge.shapeNorm_eq hp hMoment hμ) x).symm, μ.2⟩

/-- **The shape theorem** under (H_p) and (H_0), from the library. -/
theorem shape_theorem (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    ∀ᵐ ω ∂weightLaw F, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm F (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ⟩ := Bridge.exists_isShapeNorm hp hMoment hAtom
  rw [Bridge.shapeNorm_eq hp hMoment hμ]
  exact hμ

end AhlbergHoffmanStrict
