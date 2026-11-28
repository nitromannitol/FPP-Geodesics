/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O009
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O022
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O023
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O024
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.Collection

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `physical_collection_comparison`. The connectors attach to the h-face
exterior vertices (`RealizedAccess.exterior`), and `sourceDesign` scales the envelope window by
`exteriorGeometryFactor`, so the arms `C_{W₋}(a, x₀)`, `C_{W₊}(y₀, b)` from the exterior vertices to
the attachment centers lie in the envelope windows of the attachment cells and are charged to
`U_in + U_out`. Its windows premise is `exterior_windows`
(the h-face exterior windows). -/
theorem physical_collection_comparison_obligation
    (hO009 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_U_agrees)
    (hO022 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_grid_valid)
    (hO023 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.exterior_windows)
    (hO024 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.exterior_detours_exist) :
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
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)) (L : ℝ),
    (1 : ℝ) ≤ L →
      ∀ (x : AhlbergHoffman.Strict.R415.P4.Plane),
        ∀ᵐ (ω : I.Ω) ∂I.Q F,
          ∀
            Γ ∈
              AhlbergHoffman.Strict.R415.P4.collectionFamily AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice
                AhlbergHoffman.Strict.R415.Recipes.Access.quadrant (1 : ℝ) L x,
            (∀ w ∈ Γ,
                (0 : NNReal) <
                  AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawReward hPF hp hMoment hμ D I o
                    (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t
                    (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) →
              ∑ w ∈ Γ,
                  (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawReward hPF hp hMoment hμ D I o
                        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
                    ℝ) ≤
                AhlbergHoffman.Strict.R415.Closure.RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω +
                    (List.map
                        (fun
                            (pr :
                              Option AhlbergHoffman.Strict.R415.Recipes.Access.Site ×
                                Option AhlbergHoffman.Strict.R415.Recipes.Access.Site) =>
                          ∑ e ∈ AhlbergHoffman.Strict.R415.Recipes.Access.connTerms L x pr.1 pr.2,
                            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t)
                              Sp v π e ω)
                        (AhlbergHoffman.Strict.R415.Recipes.Access.chainPairs Option.none
                          (AhlbergHoffman.Strict.R415.Recipes.Access.chainOrder (1 : ℝ) Γ))).sum +
                  ∑ w ∈ Γ,
                    (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o
                              ((D.type t).inCell +
                                AhlbergHoffman.Strict.R415.Recipes.Access.siteVec
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w))
                              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).toReal +
                          (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o
                              ((D.type t).outCell +
                                AhlbergHoffman.Strict.R415.Recipes.Access.siteVec
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w))
                              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).toReal) /
                        I.β -
                      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
                        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w)
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm
  exact fun v t π L hL x => Proofs.PilotPhysical.physical_collection_comparison_of hPF hp hMoment hμ
    (sourceDesign p I.plan.g o I.plan.H m) I o t _ v π L hL x
    (hO022 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm v π)
    (fun w => hO023 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm t
      (Recipes.Access.sparseSite _ v w) π)
    (hO024 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm v t π)
    (fun c => hO009 hPF hp hMoment hAtom hμ (sourceDesign p I.plan.g o I.plan.H m) I hH hC hdiv
      hfine o c π)
    (Proofs.PilotPhysical.ae_arm_bounds hPF hp hMoment hμ I hdiv hfine o m _ v t π)

/-- Discharge the previously listed source lemmas. -/
theorem physical_collection_comparison :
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
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)) (L : ℝ),
    (1 : ℝ) ≤ L →
      ∀ (x : AhlbergHoffman.Strict.R415.P4.Plane),
        ∀ᵐ (ω : I.Ω) ∂I.Q F,
          ∀
            Γ ∈
              AhlbergHoffman.Strict.R415.P4.collectionFamily AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice
                AhlbergHoffman.Strict.R415.Recipes.Access.quadrant (1 : ℝ) L x,
            (∀ w ∈ Γ,
                (0 : NNReal) <
                  AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawReward hPF hp hMoment hμ D I o
                    (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t
                    (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) →
              ∑ w ∈ Γ,
                  (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawReward hPF hp hMoment hμ D I o
                        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
                    ℝ) ≤
                AhlbergHoffman.Strict.R415.Closure.RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω +
                    (List.map
                        (fun
                            (pr :
                              Option AhlbergHoffman.Strict.R415.Recipes.Access.Site ×
                                Option AhlbergHoffman.Strict.R415.Recipes.Access.Site) =>
                          ∑ e ∈ AhlbergHoffman.Strict.R415.Recipes.Access.connTerms L x pr.1 pr.2,
                            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t)
                              Sp v π e ω)
                        (AhlbergHoffman.Strict.R415.Recipes.Access.chainPairs Option.none
                          (AhlbergHoffman.Strict.R415.Recipes.Access.chainOrder (1 : ℝ) Γ))).sum +
                  ∑ w ∈ Γ,
                    (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o
                              ((D.type t).inCell +
                                AhlbergHoffman.Strict.R415.Recipes.Access.siteVec
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w))
                              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).toReal +
                          (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o
                              ((D.type t).outCell +
                                AhlbergHoffman.Strict.R415.Recipes.Access.siteVec
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w))
                              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).toReal) /
                        I.β -
                      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
                        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w)
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))) :=
  physical_collection_comparison_obligation @AhlbergHoffman.Strict.R415.Closure.local_U_agrees @AhlbergHoffman.Strict.R415.Closure.corridor_grid_valid @AhlbergHoffman.Strict.R415.Closure.exterior_windows @AhlbergHoffman.Strict.R415.Closure.exterior_detours_exist

end AhlbergHoffman.Strict.R415.Closure
