/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Final2Env

/-! # The good variation path family

Assembly of the measurable variation path family with its covariance, change of parameter
and expectation fields. -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Covariance of the constructed family under lattice translation of the environment. -/
theorem covariance_fields
    (P : Measure Config) [IsProbabilityMeasure P] (hT : IsTranslationInvariant P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τf : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {C : Config → ℕ → Cocycle} {Ba Bb : Config → Cocycle}
    (hσcov : ∀ z ω, Set.range (fun n k => σ (latticeShift z ω) n k + z) = Set.range (σ ω))
    (henv : ∀ᵐ ω ∂P, EnvData Ga Gb ω (L ω) (B ω) (τf ω) (σ ω) (C ω) (Ba ω) (Bb ω)) (z : Vertex) :
    ∀ᵐ ω ∂P,
      (∀ t ∈ Icc 0 (L ω), B (latticeShift z ω) (rParam L B ω z t) = shiftCocycle z (B ω t)) ∧
      rParam L B ω z 0 = 0 ∧ rParam L B ω z (L ω) = L (latticeShift z ω) ∧
      MonotoneOn (rParam L B ω z) (Icc 0 (L ω)) ∧
      rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω)) := by
  have hC : ∀ᵐ ω ∂P, ∀ n, IsBusemann ω (σ ω n) (C ω n) := henv.mono fun _ h => h.busemann
  have hpair := ae_range_selected_busemann_translate P hT hσcov hC z
  have henv' := (hT z).quasiMeasurePreserving.ae henv
  filter_upwards [henv, henv', hpair, hGa.1.2.2.1, hGb.1.2.2.1] with ω h h' hp hcaov hcbov
  have hcovA : ∀ k, Ga (latticeShift z ω) 0 k + z = Ga ω z k := fun k => by
    rw [hcaov 0 z]
    simp only [zero_add, sub_add_cancel]
  have hcovB : ∀ k, Gb (latticeShift z ω) 0 k + z = Gb ω z k := fun k => by
    rw [hcbov 0 z]
    simp only [zero_add, sub_add_cancel]
  have hBa : Ba (latticeShift z ω) = shiftCocycle z (Ba ω) :=
    busemann_cov_of_canonical hcovA (h'.ba 0) (h.ba z)
  have hBb : Bb (latticeShift z ω) = shiftCocycle z (Bb ω) :=
    busemann_cov_of_canonical hcovB h'.vp.right_busemann
      (R418.IsBusemann.of_coalesce h.vp.right_busemann (h.hcb 0 z))
  exact covariance_at h h' h'.metric hcovA hp hBa hBb

/-- The amended path-construction theorem: a measurable, translation covariant family of
variation paths of integrable length. -/
theorem exists_goodVariationPath
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hfacts : GapFacts P Ga Gb)
    (hnonempty : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∃ L : Config → ℝ, ∃ B : Config → ℝ → Cocycle,
    ∃ τ : Config → ℕ → ℝ, ∃ σ : Config → ℕ → Ray,
    ∃ Ba Bb : Config → Cocycle,
      MeasurablePathFamily P L B τ σ Ba Bb ∧
      (∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) ∧
      Integrable L P ∧
      ∫ ω, L ω ∂P ≤ 4 * ∑' e : EdgeIndex,
        edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P := by
  obtain ⟨L, B, τf, σ, C, Ba, Bb, hLm, hBm, hτm, hσm, hBam, hBbm, hder, hσcov, henv, hLi,
    hLint⟩ := exists_measurable_variationFamily_env P hP hGa hGb hfacts hnonempty
  have hcov := covariance_fields P hP.ergodic.1 hGa hGb hσcov henv
  refine ⟨L, B, fun ω n => τf ω (n + 2), σ, Ba, Bb, ?_, henv.mono fun _ h => h.vp, hLi, hLint⟩
  refine
    { length_measurable := hLm
      coordinate_measurable := hBm
      param_measurable := hτm
      ray_measurable := hσm
      left_measurable := hBam
      right_measurable := hBbm
      coordinate_covariant := fun z => ?_
      param_zero := fun z => ?_
      param_length := fun z => ?_
      param_monotone := fun z => ?_
      param_image := fun z => ?_
      deriv_measurable := hder }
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

end AhlbergHoffman.A2.PartB.CornerFlux
