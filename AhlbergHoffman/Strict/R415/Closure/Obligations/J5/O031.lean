/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.SparseTemplates

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- **Compatible sparse templates** (`compatible_sparse_templates`). -/
theorem compatible_sparse_templates :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p) (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ))
    (ν :
      Fin ((2 : ℕ) * AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H + (1 : ℕ)) →
        Fin (↑I.plan.phaseSize : ℕ)),
    ∃ (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
      ∀ (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site)
        (i : Fin ((2 : ℕ) * AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H + (1 : ℕ))),
        π
            (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.keys I o
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H)
              (AhlbergHoffman.Strict.R415.Recipes.Access.siteVec
                (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w))
              i) =
          ν i := by
  intro P _ F _ p μ S _ _ _ _ _ I _ _ _ _ o m _ D Sp v ν
  refine Proofs.PilotAccess.compatible_templates I o _ Sp ?_ v ν
  simp only [Sp, corridorSpacing, PNat.mk_coe]
  omega

end AhlbergHoffman.Strict.R415.Closure
