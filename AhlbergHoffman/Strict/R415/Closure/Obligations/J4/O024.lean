/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O022
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O023
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.HFaceDetours

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `exterior_detours_exist` (restated). The exterior vertices are at the
h-level `K(|a|+|b|)` beyond the test slab (`RealizedAccess.exterior`), with the
corridor spacing scaled by `exteriorGeometryFactor` through the envelope window: every exterior vertex
then lies in its own corridor cell, outside every halo, for EVERY road geometry (with
the unscaled spacing the statement fails for degenerate slopes). Proof outline: from the
portal along the corridor line, then perpendicular into the site's box from below (above, for exits)
the slab, by staircase lattice walks. -/
theorem exterior_detours_exist_obligation
    (_hO022 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_grid_valid)
    (_hO023 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.exterior_windows) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ (ω : I.Ω) ∂I.Q F,
      ∀ (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
        have ξ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω;
        have C := AhlbergHoffman.Strict.R415.Closure.RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v;
        have z := AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w;
        have ty := D.type t;
        have x :=
          ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                    (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel ty.incoming z) ξ).1 :
                (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
            (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o ty z Bool.false ξ);
        have y :=
          ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                    (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel ty.outgoing z) ξ).1 :
                (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
            (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o ty z Bool.true ξ);
        (∃ (γ :
            AhlbergHoffman.grid.Walk
              (((C.A (AhlbergHoffman.Strict.R415.Recipes.Access.portalSW w).1 ξ).1 : (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
                (C.mA (AhlbergHoffman.Strict.R415.Recipes.Access.portalSW w).1
                  (AhlbergHoffman.Strict.R415.Recipes.Access.portalSW w).2 ξ))
              x),
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exteriorWalk D I o ty Sp v γ) ∧
          ∃ (γ :
            AhlbergHoffman.grid.Walk y
              (((C.A (AhlbergHoffman.Strict.R415.Recipes.Access.portalNE w).1 ξ).1 : (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
                (C.mA (AhlbergHoffman.Strict.R415.Recipes.Access.portalNE w).1
                  (AhlbergHoffman.Strict.R415.Recipes.Access.portalNE w).2 ξ))),
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exteriorWalk D I o ty Sp v γ) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm
  exact fun v t π =>
    Proofs.PilotCorridors3.exterior_detours_hface hPF hp hMoment hμ I hdiv hfine o m v t π

/-- Discharge the previously listed source lemmas. -/
theorem exterior_detours_exist :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ (ω : I.Ω) ∂I.Q F,
      ∀ (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
        have ξ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω;
        have C := AhlbergHoffman.Strict.R415.Closure.RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v;
        have z := AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w;
        have ty := D.type t;
        have x :=
          ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                    (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel ty.incoming z) ξ).1 :
                (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
            (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o ty z Bool.false ξ);
        have y :=
          ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                    (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel ty.outgoing z) ξ).1 :
                (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
            (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o ty z Bool.true ξ);
        (∃ (γ :
            AhlbergHoffman.grid.Walk
              (((C.A (AhlbergHoffman.Strict.R415.Recipes.Access.portalSW w).1 ξ).1 : (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
                (C.mA (AhlbergHoffman.Strict.R415.Recipes.Access.portalSW w).1
                  (AhlbergHoffman.Strict.R415.Recipes.Access.portalSW w).2 ξ))
              x),
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exteriorWalk D I o ty Sp v γ) ∧
          ∃ (γ :
            AhlbergHoffman.grid.Walk y
              (((C.A (AhlbergHoffman.Strict.R415.Recipes.Access.portalNE w).1 ξ).1 : (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
                (C.mA (AhlbergHoffman.Strict.R415.Recipes.Access.portalNE w).1
                  (AhlbergHoffman.Strict.R415.Recipes.Access.portalNE w).2 ξ))),
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exteriorWalk D I o ty Sp v γ) :=
  exterior_detours_exist_obligation @AhlbergHoffman.Strict.R415.Closure.corridor_grid_valid @AhlbergHoffman.Strict.R415.Closure.exterior_windows

end AhlbergHoffman.Strict.R415.Closure
