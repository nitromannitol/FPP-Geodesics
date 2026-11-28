/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesAux
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesAvg
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesMarkov
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesCut

/-!
# Cell masses and random-offset cell averages

`cellMass_mono`, `cellMass_eq_of_cellBlock_eq`, `blockOrigin_zero_of_mem_boxFinset`
(in `CellAveragesAux`), `tendsto_integral_abs_cellAverage_sub` (in `CellAveragesAvg`), and the convergence
in probability of the random-offset cell averages of the cut masses to their means.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartD

theorem tendsto_measure_cellAverage_endpoints (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) {r : Plane →L[ℝ] ℝ}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) |
      cellMass M (Gm p.1 0) N p.1 p.2 0 (Ga p.1 0) <
        (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) - δ}) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) |
      (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) + δ <
        (∑ k ∈ boxFinset N, cutMassLT (M p.1 (blockOrigin N p.2 0 + k)) p.1
          (blockOrigin N p.2 0 + k) (Gm p.1 0) (Gb p.1 0)) / ((boxFinset N).card : ℝ)})
      atTop (𝓝 0) := by
  have hmet := ae_isMetricConfig P hP
  have hI1 : ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P =
      ∫ ω, cellObsLE M Gm Ga ω ∂P :=
    integral_congr_ae (hmet.mono fun ω hω => (cellObsLE_of_metric hω).symm)
  have hI2 : ∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P =
      ∫ ω, cellObsLT M Gm Gb ω ∂P :=
    integral_congr_ae (hmet.mono fun ω hω => (cellObsLT_of_metric hω).symm)
  have h1 := (tendsto_measure_cellAverage_deviation P hP.ergodic
    (measurable_cellObsLE hM hGm.1.1 hGa.1.1) (abs_cellObsLE_le_one M Gm Ga)
    (T := fun ω u => cutMass (M ω u) ω u (Gm ω 0) (Ga ω 0))
    (ae_cutMass_eq_cellObsLE P hP hGa hGm M hM) hδ).1
  have h2 := (tendsto_measure_cellAverage_deviation P hP.ergodic
    (measurable_cellObsLT hM hGm.1.1 hGb.1.1) (abs_cellObsLT_le_one M Gm Gb)
    (T := fun ω u => cutMassLT (M ω u) ω u (Gm ω 0) (Gb ω 0))
    (ae_cutMassLT_eq_cellObsLT P hP hGb hGm M hM) hδ).2
  rw [← hI1] at h1
  rw [← hI2] at h2
  exact ⟨h1, h2⟩

end AhlbergHoffman.A2.PartD
