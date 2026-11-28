/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.RealizedRoutes
import Mathlib.Tactic

/-! # The physical collection comparison

At a sample where the corridor grid is valid, every sparse test has exterior detours,
the exterior vertices are outside the cut windows and inside the envelope windows
(`ArmWindows`), and the calibration dominates every route cost, a directed chain of positive rewards
is routed as follows:
* corridor connectors: exit detour, staircase, entry detour (`connRoute`), whose corrected cost is
  at most `β` times their corridor terms plus the detour slack (`corrected_connRoute_le`);
* tests: incoming arm, a nearly optimal tunnel path, outgoing arm (`testPieces`), whose corrected
  cost is `−β u_w` plus slack plus the arms. The arms are bounded by `U_in + U_out`.

The calibration lower bound and the telescoping of corrected costs then give
`∑ u_w ≤ endpoint + ∑ conn + ∑ (U_in + U_out)/β + slack` (`route_bound`). The slack is arbitrary,
`U = localU` almost surely, and `rawReward_w = u_w − charge_w` for positive rewards. Together
these give `physical_collection_comparison_of`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Route

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (D : AccessDesign) (I : Run P p S) (o : Fin 2) (t : Fin D.τ) (Sp : ℕ+)
  (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane)

/-- The corridor vertex of a portal. -/
def portalVertex (ξ : I.Ω) (q : ℤ × ℤ) : ℤ × ℤ :=
  ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A q.1 ξ).1.1
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA q.1 q.2 ξ)

/-- The entry vertex of a test: the exterior occurrence on its incoming road. -/
def entryVertex (ξ : I.Ω) (w : Site) : ℤ × ℤ :=
  (RealizedAccess.road I o (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ).1.1
    (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) false ξ)

/-- The exit vertex of a test: the exterior occurrence on its outgoing road. -/
def exitVertex (ξ : I.Ω) (w : Site) : ℤ × ℤ :=
  (RealizedAccess.road I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ).1.1
    (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) true ξ)

/-- The exit port of a connector (`none`: the start of the square). -/
def outPt (ξ : I.Ω) : Option Site → MetricGraphPoint
  | none => (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt ξ (squareLow L x)
  | some w => Roads.walkPointGraph
      (RealizedAccess.road I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ)
      (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) true ξ)

/-- The entry port of a connector (`none`: the end of the square). -/
def inPt (ξ : I.Ω) : Option Site → MetricGraphPoint
  | none => (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt ξ (squareHigh L x)
  | some w => Roads.walkPointGraph
      (RealizedAccess.road I o (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ)
      (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) false ξ)

/-- The gauge at an exit port. -/
def gOut (ξ : I.Ω) : Option Site → ℝ
  | none => (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge ξ (squareLow L x)
  | some w => RealizedAccess.gauge hPF hp hMoment hμ I o
      (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ
      (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) true ξ)

/-- The gauge at an entry port. -/
def gIn (ξ : I.Ω) : Option Site → ℝ
  | none => (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge ξ (squareHigh L x)
  | some w => RealizedAccess.gauge hPF hp hMoment hμ I o
      (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ
      (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) false ξ)

/-- The exit detour at the start of a connector. -/
def preRoute (ξ : I.Ω)
    (γout : ∀ w, grid.Walk (exitVertex D I o t Sp v ξ w)
      (portalVertex hPF hp hMoment hμ I o Sp v ξ (portalNE w))) : Option Site → List RoutePiece
  | none => []
  | some w => walkPiece (γout w)

/-- The entry detour at the end of a connector. -/
def postRoute (ξ : I.Ω)
    (γin : ∀ w, grid.Walk (portalVertex hPF hp hMoment hμ I o Sp v ξ (portalSW w))
      (entryVertex D I o t Sp v ξ w)) : Option Site → List RoutePiece
  | none => []
  | some w => walkPiece (γin w)

/-- The route of a connector: exit detour, staircase, entry detour. -/
def connRoute (ξ : I.Ω)
    (γin : ∀ w, grid.Walk (portalVertex hPF hp hMoment hμ I o Sp v ξ (portalSW w))
      (entryVertex D I o t Sp v ξ w))
    (γout : ∀ w, grid.Walk (exitVertex D I o t Sp v ξ w)
      (portalVertex hPF hp hMoment hμ I o Sp v ξ (portalNE w)))
    (a b : Option Site) : List RoutePiece :=
  preRoute hPF hp hMoment hμ D I o t Sp v ξ γout a ++
  ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).stair ξ (outIdx L x a) (inIdx L x b) ++
    postRoute hPF hp hMoment hμ D I o t Sp v ξ γin b)

theorem vertex_portalVertex (ξ : I.Ω) (q : ℤ × ℤ) :
    MetricGraph.vertex (portalVertex hPF hp hMoment hμ I o Sp v ξ q) =
      (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt ξ q :=
  (Roads.walkPointGraph_int _ _).symm

theorem vertex_entryVertex (ξ : I.Ω) (w : Site) :
    MetricGraph.vertex (entryVertex D I o t Sp v ξ w) = inPt hPF hp hMoment hμ D I o t Sp v L x ξ
      (some w) :=
  (Roads.walkPointGraph_int _ _).symm

theorem vertex_exitVertex (ξ : I.Ω) (w : Site) :
    MetricGraph.vertex (exitVertex D I o t Sp v ξ w) = outPt hPF hp hMoment hμ D I o t Sp v L x ξ
      (some w) :=
  (Roads.walkPointGraph_int _ _).symm

/-- **A connector is a route** on a valid grid, when it goes up the grid. -/
theorem isRoute_connRoute (ξ : I.Ω)
    (hv : (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).Valid ξ)
    (γin : ∀ w, grid.Walk (portalVertex hPF hp hMoment hμ I o Sp v ξ (portalSW w))
      (entryVertex D I o t Sp v ξ w))
    (γout : ∀ w, grid.Walk (exitVertex D I o t Sp v ξ w)
      (portalVertex hPF hp hMoment hμ I o Sp v ξ (portalNE w)))
    (a b : Option Site) (hab : outIdx L x a ≤ inIdx L x b) :
    IsRoute (outPt hPF hp hMoment hμ D I o t Sp v L x ξ a)
      (connRoute hPF hp hMoment hμ D I o t Sp v L x ξ γin γout a b)
      (inPt hPF hp hMoment hμ D I o t Sp v L x ξ b) := by
  have hstair := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).toMeetGrid ξ
    hv).isRoute_staircase (Prod.le_def.1 hab).1 (Prod.le_def.1 hab).2
  change IsRoute ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt ξ (outIdx L x a))
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).stair ξ (outIdx L x a)
      (inIdx L x b))
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt ξ (inIdx L x b)) at hstair
  refine isRoute_append ?_ (isRoute_append hstair ?_)
  · cases a with
    | none => exact rfl
    | some w =>
      exact isRoute_walkPiece (γout w) (vertex_exitVertex hPF hp hMoment hμ D I o t Sp v L x ξ w)
        (vertex_portalVertex hPF hp hMoment hμ I o Sp v ξ (portalNE w))
  · cases b with
    | none => exact rfl
    | some w =>
      exact isRoute_walkPiece (γin w) (vertex_portalVertex hPF hp hMoment hμ I o Sp v ξ (portalSW w))
        (vertex_entryVertex hPF hp hMoment hμ D I o t Sp v L x ξ w)

/-- **The corrected cost of a connector** is at most `β` times its corridor terms plus the slack of
its two detours. -/
theorem corrected_connRoute_le (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hv : (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).Valid (withPhases I π ω))
    (γin : ∀ w, grid.Walk (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalSW w))
      (entryVertex D I o t Sp v (withPhases I π ω) w))
    (γout : ∀ w, grid.Walk (exitVertex D I o t Sp v (withPhases I π ω) w)
      (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalNE w)))
    (a b : Option Site) (hab : outIdx L x a ≤ inIdx L x b) {ε : ℝ} (hε : 0 ≤ ε)
    (hin : ∀ w, (walkCost (RealizedAccess.environment I o (withPhases I π ω)) (γin w) : ℝ) -
        I.f.h (toPlane (entryVertex D I o t Sp v (withPhases I π ω) w) -
          toPlane (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalSW w))) -
        gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w) +
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge (withPhases I π ω)
          (portalSW w) ≤
      I.β * RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (.entry w) ω + ε)
    (hout : ∀ w, (walkCost (RealizedAccess.environment I o (withPhases I π ω)) (γout w) : ℝ) -
        I.f.h (toPlane (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalNE w)) -
          toPlane (exitVertex D I o t Sp v (withPhases I π ω) w)) -
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge (withPhases I π ω)
          (portalNE w) +
        gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w) ≤
      I.β * RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (.exit w) ω + ε) :
    correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω))
        (connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) γin γout a b)
        (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) a)
        (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) b)
        (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) a)
        (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) b) ≤
      I.β * ∑ e ∈ connTerms L x a b,
          RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω + 2 * ε := by
  have hβ := I.β_pos
  unfold connRoute
  rw [correctedRoute_append I.f.h (RealizedAccess.environment I o (withPhases I π ω)) _ _ _
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
        (outIdx L x a)) _ _
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge (withPhases I π ω)
        (outIdx L x a)),
    correctedRoute_append I.f.h (RealizedAccess.environment I o (withPhases I π ω)) _ _ _
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
        (inIdx L x b)) _ _
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge (withPhases I π ω)
        (inIdx L x b)),
    corrected_stair_realized hPF hp hMoment hμ D I o (D.type t) Sp v π ω hv hab]
  have hsum : ∑ e ∈ connTerms L x a b,
      RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω =
      ∑ e ∈ preTerms a, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω +
        (∑ e ∈ stairTerms (outIdx L x a) (inIdx L x b),
          RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω +
        ∑ e ∈ postTerms b, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω) := by
    simp only [connTerms, Finset.sum_disjUnion]
  rw [hsum]
  have hpre : correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω))
      (preRoute hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) γout a)
      (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) a)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
        (outIdx L x a))
      (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) a)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge (withPhases I π ω)
        (outIdx L x a)) ≤
      I.β * ∑ e ∈ preTerms a, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω +
        ε := by
    cases a with
    | none =>
      simp only [preRoute, correctedRoute, routeCost_nil, outPt, gOut, outIdx, sub_self, map_zero,
        preTerms, Finset.sum_empty, mul_zero, zero_add]
      linarith
    | some w =>
      refine le_trans (le_of_eq (corrected_walkPiece I.f.h
        (RealizedAccess.environment I o (withPhases I π ω)) (γout w)
        (vertex_exitVertex hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) w)
        (vertex_portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalNE w)) _ _)) ?_
      simp only [preTerms, Finset.sum_singleton]
      exact hout w
  have hpost : correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω))
      (postRoute hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) γin b)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
        (inIdx L x b))
      (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) b)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge (withPhases I π ω)
        (inIdx L x b))
      (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) b) ≤
      I.β * ∑ e ∈ postTerms b, RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω +
        ε := by
    cases b with
    | none =>
      simp only [postRoute, correctedRoute, routeCost_nil, inPt, gIn, inIdx, sub_self, map_zero,
        postTerms, Finset.sum_empty, mul_zero, zero_add]
      linarith
    | some w =>
      refine le_trans (le_of_eq (corrected_walkPiece I.f.h
        (RealizedAccess.environment I o (withPhases I π ω)) (γin w)
        (vertex_portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalSW w))
        (vertex_entryVertex hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) w) _ _)) ?_
      simp only [postTerms, Finset.sum_singleton]
      exact hin w
  rw [mul_add, mul_add]
  linarith

end Route

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical
