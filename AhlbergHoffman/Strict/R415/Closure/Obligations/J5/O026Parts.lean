/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.ExteriorMerge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.CorridorMerge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.ExteriorVertexMerge

/-! # The split of the unobserved-coordinates statement for corridor terms

`corridor_terms_unobserved` asks that each corridor term equal a.e. its kernel on the unobserved
coordinates, i.e. that the raw term read no observed (test-cell) coordinate. Every component of a
raw term is local: on the merged sample `merge (observed)ᶜ x y` (unobserved coordinates of `x`,
observed ones of `y`) it equals its value at `x`, for `(Q ⊗ Q)`-almost every pair `(x, y)`. The
roads, the meetings and the exterior vertex are exact (window records are functions of the
unobserved nominal tube inputs), but the raw costs and the interpolated gauges read the environment
along a road's ACTUAL path, and a run's roads track their tubes only almost surely
(`AdmissibleRoad.tracking`): on a null set a road may leave its tube and cross the observed region.
Every leaf is therefore stated for almost every pair, the form `term_ae_eq_of_merge` consumes.
* Corridors are `Sp/2` away from every site, `Sp = 200 (testRadius + 1)`;
  `AdmissibleRoad.locality` makes every window record of a corridor road a function of its radius-10
  tube inputs, all unobserved; normalized roads agreeing on every window are equal
  (`PilotReplacement.eq_of_windowShift`). Meetings, phased gauges (registration squares of radius
  `8(H+3)+20`) and raw costs along corridors follow.
* The test road's exterior vertex lies at the h-level `K(|a|+|b|)` beyond the observed slab
  (`RealizedAccess.exterior`): its window there is unobserved, so the vertex and the
  gauge there agree (the occurrence numbers may differ, the vertex is selected by its clock,
  `cutParameter`).
* Exterior walks avoid the halo with margin `+2`, so their costs read unobserved edges only.

Leaves:
* `corridor_grid_merge_eq`: corridor roads, meetings, gauges and raw costs.
* `exterior_vertex_merge_eq`: the exterior vertex and its gauge.
* `corridor_road_terms_merge_eq`: segment and turn terms, from `corridor_grid_merge_eq`.
* `corridor_detour_terms_merge_eq`: entry and exit terms, from `corridor_grid_merge_eq`,
  `exterior_vertex_merge_eq` and the exterior walk class.
`corridor_terms_unobserved` itself is proved from the last two (`term_ae_eq_of_merge`, below), with
no other assumption.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `corridor_grid_merge_eq`, for `(Q ⊗ Q)`-almost every pair `(x, y)`: the raw
costs read the roads' actual paths, which track their tubes only almost surely. -/
theorem corridor_grid_merge_eq_obligation :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    have ω := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π
      (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2);
    have ω₀ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π q.1;
    have C := AhlbergHoffman.Strict.R415.Closure.RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v;
    (∀ k, C.A k ω = C.A k ω₀) ∧ (∀ l, C.B l ω = C.B l ω₀) ∧
    (∀ k l, C.mA k l ω = C.mA k l ω₀) ∧ (∀ k l, C.mB k l ω = C.mB k l ω₀) ∧
    (∀ k (u : ℝ), C.gA k ω u = C.gA k ω₀ u) ∧ (∀ l (u : ℝ), C.gB l ω u = C.gB l ω₀ u) ∧
    (∀ k (u u' : ℝ), AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (C.A k ω) u u' =
      AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω₀) (C.A k ω₀) u u') ∧
    (∀ l (u u' : ℝ), AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (C.B l ω) u u' =
      AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω₀) (C.B l ω₀) u u')) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm D Sp v t π
  filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae
    (Proofs.PilotCorridors2.ae_tracked I hPF hdiv o π)] with q hq
  exact Proofs.PilotCorridors3.corridor_grid_merge_of hPF hp hMoment hμ D I hdiv hfine o (D.type t)
    Sp v (RealizedAccess.testRadius D I.plan.H) rfl
    (Proofs.PilotCorridors3.corridor_spacing_source I o m t) π q.1 q.2 hq.1 hq.2

/-- Discharge (no source premises). -/
theorem corridor_grid_merge_eq :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    have ω := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π
      (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2);
    have ω₀ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π q.1;
    have C := AhlbergHoffman.Strict.R415.Closure.RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v;
    (∀ k, C.A k ω = C.A k ω₀) ∧ (∀ l, C.B l ω = C.B l ω₀) ∧
    (∀ k l, C.mA k l ω = C.mA k l ω₀) ∧ (∀ k l, C.mB k l ω = C.mB k l ω₀) ∧
    (∀ k (u : ℝ), C.gA k ω u = C.gA k ω₀ u) ∧ (∀ l (u : ℝ), C.gB l ω u = C.gB l ω₀ u) ∧
    (∀ k (u u' : ℝ), AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (C.A k ω) u u' =
      AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω₀) (C.A k ω₀) u u') ∧
    (∀ l (u u' : ℝ), AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω) (C.B l ω) u u' =
      AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o ω₀) (C.B l ω₀) u u')) :=
  corridor_grid_merge_eq_obligation

/-- Conditional form of `exterior_vertex_merge_eq`, for `(Q ⊗ Q)`-almost every pair; the vertex is
exact, its interpolated gauge reads raw costs along the road's actual path. -/
theorem exterior_vertex_merge_eq_obligation :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    have ω := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π
      (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2);
    have ω₀ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π q.1;
    have _C := AhlbergHoffman.Strict.R415.Closure.RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v;
    ∀ (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (out : Bool),
      have z := AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w;
      have l := AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel (if out then (D.type t).outgoing else (D.type t).incoming) z;
      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l ω).1.1 (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω) =
          (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l ω₀).1.1 (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω₀) ∧
        AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gauge hPF hp hMoment hμ I o l ω ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω : ℤ) : ℝ) =
          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gauge hPF hp hMoment hμ I o l ω₀ ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω₀ : ℤ) : ℝ)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm D Sp v t π
  filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae
    (Proofs.PilotCorridors3.ae_tracking_all hPF I o π)] with q hq
  exact Proofs.PilotCorridors3.exterior_vertex_merge_of hPF hp hMoment hμ D I hdiv hfine o _ _ Sp v
    (RealizedAccess.testRadius D I.plan.H) rfl (Proofs.PilotCorridors3.exterior_spacing_source I o m t)
    π q.1 q.2 hq

/-- Discharge (no source premises). -/
theorem exterior_vertex_merge_eq :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    have ω := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π
      (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2);
    have ω₀ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π q.1;
    have _C := AhlbergHoffman.Strict.R415.Closure.RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v;
    ∀ (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (out : Bool),
      have z := AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w;
      have l := AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel (if out then (D.type t).outgoing else (D.type t).incoming) z;
      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l ω).1.1 (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω) =
          (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l ω₀).1.1 (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω₀) ∧
        AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gauge hPF hp hMoment hμ I o l ω ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω : ℤ) : ℝ) =
          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gauge hPF hp hMoment hμ I o l ω₀ ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.exterior D I o (D.type t) z out ω₀ : ℤ) : ℝ)) :=
  exterior_vertex_merge_eq_obligation

/-- Conditional form of `corridor_road_terms_merge_eq`, for `(Q ⊗ Q)`-almost every pair. -/
theorem corridor_road_terms_merge_eq_obligation
    (hO026c : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_grid_merge_eq) :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    (∀ k l : ℤ, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segA k l)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segA k l) q.1) ∧
    (∀ l k : ℤ, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segB l k)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segB l k) q.1) ∧
    (∀ k l : ℤ, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.turn k l)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.turn k l) q.1)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm D Sp v t π
  filter_upwards [hO026c hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm v t π] with q hq
  obtain ⟨-, -, hmA, hmB, hgA, hgB, hcA, hcB⟩ := hq
  refine ⟨fun k l => ?_, fun l k => ?_, fun k l => ?_⟩
  · simp only [D, Sp, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm, hcA, hmA, hgA]
  · simp only [D, Sp, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm, hcB, hmB, hgB]
  · simp only [D, Sp, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm, hmA, hmB, hgA, hgB]

/-- Discharge the listed source lemmas. -/
theorem corridor_road_terms_merge_eq :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    (∀ k l : ℤ, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segA k l)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segA k l) q.1) ∧
    (∀ l k : ℤ, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segB l k)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.segB l k) q.1) ∧
    (∀ k l : ℤ, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.turn k l)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.turn k l) q.1)) :=
  corridor_road_terms_merge_eq_obligation @AhlbergHoffman.Strict.R415.Closure.corridor_grid_merge_eq

/-- Conditional form of `corridor_detour_terms_merge_eq`, for `(Q ⊗ Q)`-almost every pair. -/
theorem corridor_detour_terms_merge_eq_obligation
    (hO026c : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_grid_merge_eq)
    (hO026d : closure_statement% @AhlbergHoffman.Strict.R415.Closure.exterior_vertex_merge_eq) :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    (∀ w : AhlbergHoffman.Strict.R415.Recipes.Access.Site, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.entry w)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.entry w) q.1) ∧
    (∀ w : AhlbergHoffman.Strict.R415.Recipes.Access.Site, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.exit w)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.exit w) q.1)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm D Sp v t π
  filter_upwards [hO026c hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm v t π,
    hO026d hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm v t π] with q hc hd
  obtain ⟨hA, -, hmA, hmB, hgA, hgB, -, -⟩ := hc
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨hX, hg⟩ := hd w false
    simp only [Bool.false_eq_true, ↓reduceIte] at hX hg
    simp only [D, Sp, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm]
    rw [Proofs.PilotCorridors3.detour_merge_eq _ I hfine o _ _ v π q.1 q.2, hA, hmA, hmB, hgB, hX,
      hg]
  · obtain ⟨hX, hg⟩ := hd w true
    simp only [↓reduceIte] at hX hg
    simp only [D, Sp, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm]
    rw [Proofs.PilotCorridors3.detour_merge_eq _ I hfine o _ _ v π q.1 q.2, hA, hmA, hgA, hX, hg]

/-- Discharge the listed source lemmas. -/
theorem corridor_detour_terms_merge_eq :
        (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ q ∂(I.Q F).prod (I.Q F),
    (∀ w : AhlbergHoffman.Strict.R415.Recipes.Access.Site, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.entry w)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.entry w) q.1) ∧
    (∀ w : AhlbergHoffman.Strict.R415.Recipes.Access.Site, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.exit w)
        (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o (D.type t) Sp v)ᶜ q.1 q.2) =
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.exit w) q.1)) :=
  corridor_detour_terms_merge_eq_obligation @AhlbergHoffman.Strict.R415.Closure.corridor_grid_merge_eq
    @AhlbergHoffman.Strict.R415.Closure.exterior_vertex_merge_eq

/-- **The reduction**: a raw term reading no observed coordinate at almost every
pair of samples equals a.e. its kernel on the unobserved coordinates. -/
theorem term_ae_eq_of_merge {P : Measure AhlbergHoffman.Config} [IsProbabilityMeasure P] {p : ℝ}
    {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : AhlbergHoffman.IsShapeNorm P μ)
    (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
    (o : Fin 2) (ty : AhlbergHoffman.Strict.R415.Recipes.Access.TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : AhlbergHoffman.Strict.R415.WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (e : AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm)
    (hloc : ∀ᵐ q ∂(I.Q F).prod (I.Q F),
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π e
          (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o ty Sp v)ᶜ q.1 q.2) =
        AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π e q.1) :
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.term hPF hp hMoment hμ D I o ty Sp v π e =ᵐ[I.Q F]
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π e := by
  have h := Measure.ae_ae_of_ae_prod hloc
  filter_upwards [h] with x hx
  change ∫ y, AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π e
      (AhlbergHoffman.Strict.R415.Recipes.Access.merge (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.observed D I o ty Sp v)ᶜ x y) ∂I.Q F = _
  rw [integral_congr_ae hx, integral_const, probReal_univ, one_smul]

end AhlbergHoffman.Strict.R415.Closure
