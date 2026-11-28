/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Final2
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartB.Obligations.Corner

/-!
# Existence of the variation data

The parametrization lemma in existential form: for a gap `J = (a, b)` with `𝒪_J ≠ ∅`
with positive probability, there are data `D : VarData` satisfying `IsVarParam P Ga Gb D`.

* `gapFacts_of_isGap`: the almost sure geometric facts `GapFacts` follow from A2 and the gap (the same discharge
  as in `PartB.exists_gap_dir_singleton`);
* `exists_isVarParam_of_gap`: the data `(𝔏, b, τ, σ)` of `PartB.CornerFlux.exists_goodVariationPath`, with the
  endpoint cocycles taken to be the coordinates `b_0`, `b_𝔏` of the path, together with the covariance of the
  ray family as a set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- The premises of the corner argument assemble into `GapFacts`. -/
theorem gapFacts_of_isGap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    GapFacts P Ga Gb :=
  { metric := ae_isMetricConfig P hP
    inward := PartB.ae_gap_approach P hP hab hGa hGb
    cofinal := PartB.ae_gap_cofinal P hP hab hGa hGb
    endpoint := PartB.ae_gap_busemann_tendsto P hP hab hGa hGb
    variation := fun _ hω _ _ hg hccw _ hB x y =>
      AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le hω hg hccw hB x y
    tight_path := AhlbergHoffman.A2.PartA.mem_rays_of_isTightSuccessor
    canonical := AhlbergHoffman.A2.PartA.coalescing_family_busemann }

/-- **Existence of the variation data** (the parametrization lemma): for a gap with `𝒪_J ≠ ∅` with
positive probability there are data `D = (𝔏, b, τ, σ)` with `IsVarParam P Ga Gb D`. -/
theorem exists_isVarParam_of_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hne : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∃ D : VarData, IsVarParam P Ga Gb D := by
  obtain ⟨L, B, τf, σ, C, Ba, Bb, hLm, hBm, hτm, hσm, hBam, hBbm, hder, hσcov, henv, -, -⟩ :=
    exists_measurable_variationFamily_env P hP hGa hGb (gapFacts_of_isGap P hP hab hGa hGb) hne
  have hcov := covariance_fields P hP.ergodic.1 hGa hGb hσcov henv
  refine ⟨⟨L, B, fun ω n => τf ω (n + 2), σ⟩, ?_, ?_, hσcov⟩
  · refine
      { length_measurable := hLm
        coordinate_measurable := hBm
        param_measurable := hτm
        ray_measurable := hσm
        left_measurable := fun x y => ?_
        right_measurable := fun x y => ?_
        coordinate_covariant := fun z => ?_
        param_zero := fun z => ?_
        param_length := fun z => ?_
        param_monotone := fun z => ?_
        param_image := fun z => ?_
        deriv_measurable := hder }
    · exact (hBm x y).comp (measurable_id.prodMk measurable_const)
    · exact (hBm x y).comp (measurable_id.prodMk hLm)
    · filter_upwards [hcov z] with ω h t ht x y
      exact congrFun (congrFun (h.1 t ht) x) y
    · filter_upwards [hcov z] with ω h
      exact h.2.1
    · filter_upwards [hcov z] with ω h
      exact h.2.2.1
    · filter_upwards [hcov z] with ω h
      exact h.2.2.2.1
    · filter_upwards [hcov z] with ω h
      exact h.2.2.2.2
  · filter_upwards [henv] with ω h
    have hv := h.vp
    rw [← hv.left_endpoint, ← hv.right_endpoint] at hv
    exact hv

end AhlbergHoffman.A2.PartE
