/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesAux
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesMeasAux
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesCovAux
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.CutMassCovariant

/-!
# The cut masses at the roots of a block are shifts of one observable

Almost surely, `M_u^ω[Γ⋆(ω), end(G(ω, 0)))` equals the value at `θ_u ω` of the bounded Borel observable
`ω ↦ M_0^ω[Γ⋆(ω), end(G(ω, 0)))` (set to `0` off the metric event), and likewise for the half-open
cut mass.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.A2.PartD

/-- The observable `ω ↦ M_0^ω[Γ⋆(ω), end(G(ω, 0)))`, set to `0` off the metric event. -/
noncomputable def cellObsLE (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : ℝ :=
  ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
    fun p => cutMass (M p.1 0) p.1 0 (Gm p.1 0) p.2) (ω, Ga ω 0)

/-- The observable `ω ↦ M_0^ω[Γ⋆(ω), end(G(ω, 0)))`, half-open version, set to `0` off the metric event. -/
noncomputable def cellObsLT (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : ℝ :=
  ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
    fun p => cutMassLT (M p.1 0) p.1 0 (Gm p.1 0) p.2) (ω, Ga ω 0)

theorem cellObsLE_of_metric {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} (hω : IsMetricConfig ω) :
    cellObsLE M Gm Ga ω = cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) := by
  unfold cellObsLE
  rw [Set.indicator_of_mem (show (ω, Ga ω 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω)]

theorem cellObsLT_of_metric {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} (hω : IsMetricConfig ω) :
    cellObsLT M Gm Ga ω = cutMassLT (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) := by
  unfold cellObsLT
  rw [Set.indicator_of_mem (show (ω, Ga ω 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω)]

theorem abs_cellObsLE_le_one (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : |cellObsLE M Gm Ga ω| ≤ 1 := by
  unfold cellObsLE
  by_cases hω : IsMetricConfig ω
  · rw [Set.indicator_of_mem (show (ω, Ga ω 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω),
      abs_of_nonneg (cutMass_nonneg _ _ _ _ _)]
    exact cutMass_le_one _ _ _ _ _
  · rw [Set.indicator_of_notMem (show (ω, Ga ω 0) ∉ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω)]
    simp

theorem abs_cellObsLT_le_one (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : |cellObsLT M Gm Ga ω| ≤ 1 := by
  unfold cellObsLT
  by_cases hω : IsMetricConfig ω
  · rw [Set.indicator_of_mem (show (ω, Ga ω 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω)]
    unfold cutMassLT
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast ProbabilityMeasure.apply_le_one _ _
  · rw [Set.indicator_of_notMem (show (ω, Ga ω 0) ∉ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω)]
    simp

theorem measurable_cellObsLE {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : Measurable Gm) (hGa : Measurable Ga) :
    Measurable (cellObsLE M Gm Ga) :=
  (measurable_cutMass_indicator_metric M hM (fun x k => (measurable_pi_apply k).comp
    ((measurable_pi_apply x).comp hGm)) 0).comp
    (measurable_id.prodMk ((measurable_pi_apply 0).comp hGa))

theorem measurable_cellObsLT {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : Measurable Gm) (hGa : Measurable Ga) :
    Measurable (cellObsLT M Gm Ga) :=
  (cellAvg_measurable_cutMassLT_indicator M hM (fun x k => (measurable_pi_apply k).comp
    ((measurable_pi_apply x).comp hGm)) 0).comp
    (measurable_id.prodMk ((measurable_pi_apply 0).comp hGa))

theorem ae_cutMass_eq_cellObsLE (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a : Plane →L[ℝ] ℝ} {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) :
    ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, cutMass (M ω u) ω u (Gm ω 0) (Ga ω 0) =
      cellObsLE M Gm Ga (latticeShift u ω) := by
  obtain ⟨⟨_, hray, hcov, hco⟩, _⟩ := hGa
  filter_upwards [ae_isMetricConfig P hP, ae_cutMass_latticeShift_proof P hP M hM hGm, hray, hcov, hco]
    with ω hω hcovM hr hc hcoa
  intro u
  have hθ : IsMetricConfig (latticeShift u ω) :=
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω u
  rw [cellObsLE_of_metric hθ]
  have hE : Ga (latticeShift u ω) 0 = fun k => Ga ω u k - u := by rw [hc 0 u, zero_add]
  have hg : Ga (latticeShift u ω) 0 ∈ rays (latticeShift u ω) 0 := by
    rw [hE, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hr u
  have h1 := hcovM u 0 _ hg
  have h2 : (fun k => Ga (latticeShift u ω) 0 k + u) = Ga ω u := by
    funext k; rw [hE]; simp
  rw [h2, zero_add] at h1
  rw [h1]
  exact (cutMass_eq_of_coalesce _ _ _ _ (hcoa u 0)).symm

theorem ae_cutMassLT_eq_cellObsLT (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {b : Plane →L[ℝ] ℝ} {Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGb : IsCanonicalFamily P Gb b)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) :
    ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, cutMassLT (M ω u) ω u (Gm ω 0) (Gb ω 0) =
      cellObsLT M Gm Gb (latticeShift u ω) := by
  obtain ⟨⟨_, hray, hcov, hco⟩, _⟩ := hGb
  filter_upwards [ae_isMetricConfig P hP, ae_cutMassLT_latticeShift P hP M hM hGm, hray, hcov, hco]
    with ω hω hcovM hr hc hcoa
  intro u
  have hθ : IsMetricConfig (latticeShift u ω) :=
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω u
  rw [cellObsLT_of_metric hθ]
  have hE : Gb (latticeShift u ω) 0 = fun k => Gb ω u k - u := by rw [hc 0 u, zero_add]
  have hg : Gb (latticeShift u ω) 0 ∈ rays (latticeShift u ω) 0 := by
    rw [hE, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hr u
  have h1 := hcovM u 0 _ hg
  have h2 : (fun k => Gb (latticeShift u ω) 0 k + u) = Gb ω u := by
    funext k; rw [hE]; simp
  rw [h2, zero_add] at h1
  rw [h1]
  exact (cutMassLT_eq_of_coalesce _ _ _ _ (hcoa u 0)).symm

end AhlbergHoffman.A2.PartD
