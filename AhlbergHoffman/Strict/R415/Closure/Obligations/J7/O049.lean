/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- The statement `retained_source_tour`. -/
theorem retained_source_tour :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  {t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants}
  (I :
    AhlbergHoffman.Strict.R415.Integrator.Run P p
      (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t))
  (hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (_hinitD :
    (↑((AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).1 :
        ℕ) ∣
      (↑I.n : ℕ))
  (_hinitN :
    ((AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).2 ≤
      I.n)
  (o : Fin (2 : ℕ))
  (γ :
    AhlbergHoffman.grid.Walk (0 : ℤ × ℤ)
      (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  (ω : I.Ω) (hω : ω ∈ AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I)
  (_hgeo :
    AhlbergHoffman.walkCost (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) γ =
      AhlbergHoffman.passageTime (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (0 : ℤ × ℤ)
        (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  (_hlen :
    (↑γ.length : ℝ) ≤
      AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)) *
        AhlbergHoffman.Strict.latticeL1
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.extractionTargetAt
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o) I.plan.lengthPower (↑I.n : ℕ)))
  {Mf N : ℕ} (_hMf : (0 : ℕ) < Mf) (_hN : (0 : ℕ) < N)
  (fp :
    AhlbergHoffman.Strict.R415.Geometry.FinePartition
      (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
        (↑(↑I.n : ℕ) : ℝ) γ)
      (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).ϱ (0 : ℝ) (↑γ.length : ℝ) Mf)
  (marks :
    AhlbergHoffman.Strict.R415.Geometry.ExitChain
      (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
        (↑(↑I.n : ℕ) : ℝ) γ)
      (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).K (0 : ℝ) (↑γ.length : ℝ) N)
  (_hres :
    ∀ u ∈ Set.Icc (marks.time (Fin.last N)) (↑γ.length : ℝ),
      Dist.dist
          (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
            (↑(↑I.n : ℕ) : ℝ) γ u)
          (AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
            (↑(↑I.n : ℕ) : ℝ) γ (marks.time (Fin.last N))) <
        (AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o).K),
  have _ch := AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o;
  have cuts := AhlbergHoffman.Strict.R415.Closure.cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω (AhlbergHoffman.Strict.R415.Closure.regular_of_cut hPF hp hMoment hμ I hω);
  have θ := AhlbergHoffman.Strict.R415.Closure.shapeAt hPF hp hMoment hμ I o;
  have l := AhlbergHoffman.Strict.R415.Closure.retainedSitesAt hPF hp hMoment hμ I o γ cuts ω;
  ∃ (tour : List AhlbergHoffman.Strict.R415.Recipes.Access.Site),
    AhlbergHoffman.Strict.R415.P4.latticeVisitLength (0 : ↥AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice) tour ≤
        θ.c * (↑(I.N + (1 : ℕ)) : ℝ) ∧
      l.toFinset ⊆ tour.toFinset := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ t I hdiv hfine hinitD hinitN o γ ω hω hgeo hlen Mf N
    hMf hN fp marks hres
  exact Proofs.PilotRecords.retainedSites_tour hPF hp hMoment hAtom hμ
    (ordered_numeric hPF hp hMoment hμ hAtom) I hdiv hfine ⟨hinitD, hinitN⟩ o γ hlen hN fp marks
    hres ω (regular_of_cut hPF hp hMoment hμ I hω)

end AhlbergHoffman.Strict.R415.Closure
