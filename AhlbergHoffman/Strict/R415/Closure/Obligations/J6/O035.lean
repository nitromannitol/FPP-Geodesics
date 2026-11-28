/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.HorizontalTuple

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- **Horizontal candidate wall** (`horizontal_candidate_wall`). -/
theorem horizontal_candidate_wall :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  {t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants}
  (I :
    AhlbergHoffman.Strict.R415.Integrator.Run P p
      (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) {z : ℤ × ℤ} (γ : AhlbergHoffman.grid.Walk (0 : ℤ × ℤ) z) {Mf N : ℕ}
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
  (ω : I.Ω) (_hω : ω ∈ AhlbergHoffman.Strict.R415.Closure.regular hPF hp hMoment hμ I),
  let ch := AhlbergHoffman.Strict.R415.Closure.fineAt hPF hp hMoment hμ I o;
  have D := AhlbergHoffman.Strict.R415.Closure.designAt hPF hp hMoment hμ I o;
  have m := AhlbergHoffman.Strict.R415.Closure.candidatesAt hPF hp hMoment hμ I;
  ∀ (i : Fin N),
    have a := marks.time i.castSucc;
    have b := marks.time i.succ;
    AhlbergHoffman.Strict.R415.Closure.terminalGood I o γ ch fp a b →
      have c :=
        AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
          (↑(↑I.n : ℕ) : ℝ) γ b;
      have c₀ := (⌊c (0 : Fin (2 : ℕ))⌋, ⌊c (1 : Fin (2 : ℕ))⌋);
      ∃ J ∈ AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D,
        ∀ (j : Fin (↑D.candidates : ℕ)),
          ∃ k ∈ AhlbergHoffman.Strict.R415.Closure.cutCandidates I o m γ ch fp a b ω,
            have x :=
              AhlbergHoffman.Strict.R415.Geometry.walkCoordinates (AhlbergHoffman.Strict.R415.Closure.sourceFrame I o)
                (↑(↑I.n : ℕ) : ℝ) γ (↑k : ℝ);
            (⌊x (0 : Fin (2 : ℕ))⌋, ⌊x (1 : Fin (2 : ℕ))⌋) =
              c₀ + AhlbergHoffman.Strict.R415.Recipes.Access.markOffset D.markRadius (J j) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ t I hdiv hfine o z γ Mf N fp marks ω hω
  have hpred : Proofs.PilotCutSelection.FramePred hPF hp hMoment hμ I :=
    Classical.epsilon_spec (source_frame_exists hPF hp hMoment hμ I.f I.request)
  exact fun i hgood => Proofs.PilotCutSelection.horizontal_candidate_wall_of hPF hp hMoment hμ I
    hpred hdiv hfine o γ fp marks ω hω i hgood

end AhlbergHoffman.Strict.R415.Closure
