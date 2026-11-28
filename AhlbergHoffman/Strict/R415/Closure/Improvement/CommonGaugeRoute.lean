/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CommonGauge
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonRoute
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.RouteTrips

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Improvement
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

omit hPF hp hMoment hμ in
/-- **Clearance of the padded trips.**
The earlier anchor is `4R′` periods to the left; climb its wall to the
`4R′`-high comparison road, then cross to the phased reference. Every padded
trip support misses the SAME spatial conditioning window. The two orientations
and the spare's transverse offset are included. This is geometric clearance,
not an assertion of exact locality of raw road costs. -/
theorem commonRoute_support_disjoint
    {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ) :
    ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o b : Fin 2) (w : WorldKey),
      (w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
        ∃ side i, w = transitionKey I o side i) →
      ∀ (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5),
        Disjoint (commonRouteSupport I w o b a k j)
          (commonSpatialWindow I w (preservedCopy I o b) a k) := by
  intro S I _ o b w hw a k j
  refine Proofs.PilotCommon.commonRoute_support_disjoint_of I w o b ?_ a k j
  rcases hw with rfl | ⟨side, i, rfl⟩
  · split_ifs
    · exact Gauges.orientation_worldKey _ _ _
    · exact Gauges.orientation_worldKey _ _ _
  · exact Gauges.orientation_worldKey _ _ _

/-- **Comparison along the common route.** Five local signed-trip comparisons
between the actual `commonRouteLabel`s, including NON-neighbour cuts on the
left wall and the upper comparison road. Work at fixed phases, then average;
the constant is uniform over the phase size. Use the fixed-phase
local comparisons and period-defect bounds, not the finite-cell comparison outside its neighbour scope.
`e` is a localized representative (mask the trip's cost window);
no exact spatial measurability is claimed for the raw road cost or potential.
The geometry and its disjointness are a separate statement (the clearance of the padded trips). -/
theorem commonRoute_comparison_obligation
    (_hgeometry : closure_statement% @commonRoute_support_disjoint)
    (_hfixed : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_fixedPhaseComparison) : ∃ C : StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), Side I → ∀ (o b : Fin 2) (w : WorldKey),
      (w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
        ∃ side i, w = transitionKey I o side i) →
      ∀ (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5),
        let D := fun ω =>
          Gauges.potential hPF hp hMoment hμ I
            (commonRouteLabel I w o b a k ⟨j.val + 1, by omega⟩ ω) ω -
          Gauges.potential hPF hp hMoment hμ I
            (commonRouteLabel I w o b a k ⟨j.val, by omega⟩ ω) ω
        ∃ e : I.Ω → ℝ,
          Measurable[World.observation
            (commonRouteSupport I w o b a k j ∪ Fields.phaseCoordinates (I := I))] e ∧
          Integrable e (I.Q F) ∧ Integrable D (I.Q F) ∧
          (∫ ω, |e ω - D ω| ∂I.Q F) ≤ C.at I * I.β := by
  refine ⟨fun _ H _ => 8 * (8 * ((H : ℝ) + 3) + 20) * 51, ?_⟩
  intro S I hI o b w hw a k j
  dsimp only
  obtain ⟨e, h1, h2, h3, h4⟩ :=
    Proofs.PilotCommon.commonRoute_trip hPF hp hMoment hμ I hI o b w hw a k j
  refine ⟨e, h1, h2, h3, h4.trans (le_of_eq ?_)⟩
  unfold StructuralConstant.at phasedRadius
  push_cast
  ring

/-- The comparison of consecutive labels along the common route. -/
theorem commonRoute_comparison : ∃ C : StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), Side I → ∀ (o b : Fin 2) (w : WorldKey),
      (w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
        ∃ side i, w = transitionKey I o side i) →
      ∀ (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5),
        let D := fun ω =>
          Gauges.potential hPF hp hMoment hμ I
            (commonRouteLabel I w o b a k ⟨j.val + 1, by omega⟩ ω) ω -
          Gauges.potential hPF hp hMoment hμ I
            (commonRouteLabel I w o b a k ⟨j.val, by omega⟩ ω) ω
        ∃ e : I.Ω → ℝ,
          Measurable[World.observation
            (commonRouteSupport I w o b a k j ∪ Fields.phaseCoordinates (I := I))] e ∧
          Integrable e (I.Q F) ∧ Integrable D (I.Q F) ∧
          (∫ ω, |e ω - D ω| ∂I.Q F) ≤ C.at I * I.β := by
  exact commonRoute_comparison_obligation hPF hp hMoment hμ
    @commonRoute_support_disjoint @AhlbergHoffman.Strict.R415.Closure.phased_fixedPhaseComparison

omit hPF hp hMoment hμ in
/-- **Product-kernel cancellation.** Exact product-kernel cancellation for
a function that ignores the actual spatial square (phases retained). Apply to
the local representatives of the route comparison, using the clearance of the padded trips. Reuses
`Access.signedKernel_dependsOn`; the equality concerns explicit product kernels,
so it holds pointwise even on nonintegrable sections. -/
theorem commonRoute_kernel
    {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (S : Schedule μ) (I : Run P p S) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ)
    (f : I.Ω → ℝ)
    (hf : Access.DependsOn I f
      ((commonSpatialWindow I w c a k)ᶜ ∪ Fields.phaseCoordinates (I := I))) (ω : I.Ω) :
    Access.signedKernel (I.Q F)
      (commonSpatialWindow I w c a k ∪ Fields.phaseCoordinates (I := I)) f ω =
    Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I)) f ω := by
  unfold Access.signedKernel
  congr 1
  funext y
  apply hf
  intro i hi
  by_cases hΦ : i ∈ Fields.phaseCoordinates (I := I)
  · simp only [Access.merge, Set.mem_union, hΦ, or_true, ↓reduceIte]
  · have hW : i ∉ commonSpatialWindow I w c a k := by
      rcases hi with h | h
      · exact h
      · exact absurd h hΦ
    simp only [Access.merge, Set.mem_union, hW, hΦ, or_self, ↓reduceIte]

end AhlbergHoffman.Strict.R415.Closure.Improvement
