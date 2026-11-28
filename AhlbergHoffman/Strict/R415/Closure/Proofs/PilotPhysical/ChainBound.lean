/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.Comparison
import Mathlib.Tactic

/-! # The route bound along a chain

Fix a sample `ξ = withPhases I π ω` where the corridor grid is valid, the calibration dominates every
route cost, and every test has exterior detours. For a list `l` of sites whose consecutive
connectors go up the grid, whose exterior occurrences lie outside the cut windows, and whose
improvements are positive, route the chain as follows:
* each test is crossed by its incoming arm, a nearly optimal tunnel path and its outgoing arm
  (`exists_test_piece`), of corrected cost at most `−β u_w + ε + armIn_w + armOut_w`;
* each connector is an exit detour, a staircase and an entry detour (`corrected_connRoute_le`).

The calibration lower bound and the telescoping of corrected costs give
`β ∑ u_w ≤ β endpoint + β ∑ conn + ∑ (armIn_w + armOut_w) + (3|l| + 2) ε` (`route_bound`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Two list sums -/

theorem sum_map_mul_add_const {ι : Type*} (l : List ι) (a c : ℝ) (f : ι → ℝ) :
    (l.map fun i => a * f i + c).sum = a * (l.map f).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

theorem sum_map_neg_mul_add {ι : Type*} (l : List ι) (a c : ℝ) (f g : ι → ℝ) :
    (l.map fun i => -(a * f i) + c + g i).sum =
      -(a * (l.map f).sum) + l.length * c + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

section Chain

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (D : AccessDesign) (I : Run P p S) (o : Fin 2) (t : Fin D.τ) (Sp : ℕ+)
  (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane)

/-- The incoming arm `C_{W₋}(a, x₀)` of a test: from the exterior occurrence to the center. -/
def armIn (ξ : I.Ω) (w : Site) : ℝ :=
  RealizedAccess.correctedCost hPF hp hMoment hμ I o
    (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ
    (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) false ξ : ℝ)
    (RealizedAccess.center I o (shiftLabel (D.type t).incoming (sparseSite Sp v w))
      ((D.type t).inCell + siteVec (sparseSite Sp v w)) ξ)

/-- The outgoing arm `C_{W₊}(y₀, b)` of a test: from the center to the exterior occurrence. -/
def armOut (ξ : I.Ω) (w : Site) : ℝ :=
  RealizedAccess.correctedCost hPF hp hMoment hμ I o
    (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ
    (RealizedAccess.center I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w))
      ((D.type t).outCell + siteVec (sparseSite Sp v w)) ξ)
    (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) true ξ : ℝ)

/-- The exterior occurrences lie outside the test's cut windows. -/
def ExteriorOutside (ξ : I.Ω) (w : Site) : Prop :=
  (RealizedAccess.road I o (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ).1.2
      (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) false ξ : ℝ) <
    RealizedAccess.centerLevel I o (shiftLabel (D.type t).incoming (sparseSite Sp v w))
      ((D.type t).inCell + siteVec (sparseSite Sp v w)) ξ - (D.type t).window ∧
  RealizedAccess.centerLevel I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w))
      ((D.type t).outCell + siteVec (sparseSite Sp v w)) ξ + (D.type t).window <
    (RealizedAccess.road I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ).1.2
      (RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) true ξ : ℝ)

/-- **A nearly optimal test piece**: from the incoming exterior occurrence,
along the incoming road, a nearly optimal tunnel path, and along the outgoing road to the outgoing
exterior occurrence. Its corrected cost is at most `−β u + ε` plus the two arms. -/
theorem exists_test_piece (ξ : I.Ω) (w : Site) (hw : ExteriorOutside D I o t Sp v ξ w)
    (hu : 0 < RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t) (sparseSite Sp v w) ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tp : List RoutePiece,
      IsRoute (inPt hPF hp hMoment hμ D I o t Sp v L x ξ (some w)) tp
        (outPt hPF hp hMoment hμ D I o t Sp v L x ξ (some w)) ∧
      correctedRoute I.f.h (RealizedAccess.environment I o ξ) tp
          (inPt hPF hp hMoment hμ D I o t Sp v L x ξ (some w))
          (outPt hPF hp hMoment hμ D I o t Sp v L x ξ (some w))
          (gIn hPF hp hMoment hμ D I o t Sp v L x ξ (some w))
          (gOut hPF hp hMoment hμ D I o t Sp v L x ξ (some w)) ≤
        -(I.β * RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t) (sparseSite Sp v w) ξ) +
          ε + (armIn hPF hp hMoment hμ D I o t Sp v ξ w + armOut hPF hp hMoment hμ D I o t Sp v ξ w) := by
  obtain ⟨q, hq⟩ := exists_testPath_lt hPF hp hMoment hμ I o (D.type t) (sparseSite Sp v w) ξ hu hε
  have hea : ((RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) false ξ : ℤ) : ℝ) ≤
      q.leftOccurrence := by
    by_contra h
    push Not at h
    have hc := P1.clock_monotone
      (RealizedAccess.road I o (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ) h.le
    have h2 : RealizedAccess.centerLevel I o (shiftLabel (D.type t).incoming (sparseSite Sp v w))
        ((D.type t).inCell + siteVec (sparseSite Sp v w)) ξ - (D.type t).window ≤
        (RealizedAccess.road I o (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ).1.2
          q.leftOccurrence := q.left_mem.1
    have h1 := hw.1
    linarith
  have heb : q.rightOccurrence ≤
      ((RealizedAccess.exterior D I o (D.type t) (sparseSite Sp v w) true ξ : ℤ) : ℝ) := by
    by_contra h
    push Not at h
    have hc := P1.clock_monotone
      (RealizedAccess.road I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ) h.le
    have h2 : (RealizedAccess.road I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ).1.2
          q.rightOccurrence ≤
        RealizedAccess.centerLevel I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w))
          ((D.type t).outCell + siteVec (sparseSite Sp v w)) ξ + (D.type t).window :=
      q.right_mem.2
    have h1 := hw.2
    linarith
  refine ⟨testPieces q _ _, isRoute_testPieces q hea heb, ?_⟩
  have hid := testPiece_corrected I.f.h (RealizedAccess.environment I o ξ)
    (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (D.type t).incoming (sparseSite Sp v w)) ξ)
    (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w)) ξ)
    (RealizedAccess.center I o (shiftLabel (D.type t).incoming (sparseSite Sp v w))
      ((D.type t).inCell + siteVec (sparseSite Sp v w)) ξ)
    (RealizedAccess.center I o (shiftLabel (D.type t).outgoing (sparseSite Sp v w))
      ((D.type t).outCell + siteVec (sparseSite Sp v w)) ξ) q hea heb
  refine le_trans (le_of_eq hid) ?_
  unfold armIn armOut RealizedAccess.correctedCost
  linarith [hq]

/-- **The route bound along a chain.** -/
theorem route_bound (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hv : (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).Valid (withPhases I π ω))
    (hcal : ∀ (X Y : MetricGraphPoint) (l : List RoutePiece), IsRoute X l Y →
      Calibration.graphIncrement (Gauges.calibration hPF hp hMoment hμ I.f)
          (RealizedAccess.environment I o (withPhases I π ω)) X Y ≤
        routeCost (RealizedAccess.environment I o (withPhases I π ω)) l)
    (hdet : ∀ w, (∃ γ : grid.Walk
        (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalSW w))
        (entryVertex D I o t Sp v (withPhases I π ω) w),
          RealizedAccess.exteriorWalk D I o (D.type t) Sp v γ) ∧
      (∃ γ : grid.Walk (exitVertex D I o t Sp v (withPhases I π ω) w)
        (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalNE w)),
          RealizedAccess.exteriorWalk D I o (D.type t) Sp v γ))
    (l : List Site) (hmono : ∀ pr ∈ chainPairs none l, outIdx L x pr.1 ≤ inIdx L x pr.2)
    (hout : ∀ w ∈ l, ExteriorOutside D I o t Sp v (withPhases I π ω) w)
    (hpos : ∀ w ∈ l, 0 < RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t)
      (sparseSite Sp v w) (withPhases I π ω))
    {ε : ℝ} (hε : 0 < ε) :
    I.β * (l.map fun w => RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t)
        (sparseSite Sp v w) (withPhases I π ω)).sum ≤
      I.β * RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω +
        I.β * ((chainPairs none l).map fun pr => ∑ e ∈ connTerms L x pr.1 pr.2,
          RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω).sum +
        (l.map fun w => armIn hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w +
          armOut hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w).sum +
        (3 * l.length + 2) * ε := by
  have hβ := I.β_pos
  -- nearly optimal detours
  choose γin hγin using fun w => exists_walk_lt_detour D I o (D.type t) Sp v (withPhases I π ω)
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge (withPhases I π ω)
      (portalSW w))
    (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w)) (hdet w).1 hε
  choose γout hγout using fun w => exists_walk_lt_detour D I o (D.type t) Sp v (withPhases I π ω)
    (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
    ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge (withPhases I π ω)
      (portalNE w)) (hdet w).2 hε
  -- nearly optimal tests
  have hex : ∀ w ∈ l, ∃ tp : List RoutePiece,
      IsRoute (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w)) tp
        (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w)) ∧
      correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω)) tp
          (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
          (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
          (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
          (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w)) ≤
        -(I.β * RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t) (sparseSite Sp v w)
            (withPhases I π ω)) + ε +
          (armIn hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w +
            armOut hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w) :=
    fun w hw => exists_test_piece hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) w
      (hout w hw) (hpos w hw) hε
  choose! tpf htpf using hex
  -- the chain route and the calibration
  have hfull := isRoute_chainRoute_of_pairs
    (connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) γin γout) tpf
    (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
    (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω)) none l
    (fun pr hpr => isRoute_connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) hv
      γin γout pr.1 pr.2 (hmono pr hpr))
    (fun w hw => (htpf w hw).1)
  have hc := hcal _ _ _ hfull
  have htel := corrected_chainRoute (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
    (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
    (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
    (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
    (connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) γin γout) tpf I.f.h
    (RealizedAccess.environment I o (withPhases I π ω)) none l
  have hcorr : correctedRoute I.f.h (RealizedAccess.environment I o (withPhases I π ω))
      (chainRoute (connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) γin γout) tpf
        none l)
      (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none)
      (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none)
      (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none)
      (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none) =
      routeCost (RealizedAccess.environment I o (withPhases I π ω))
          (chainRoute (connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) γin γout)
            tpf none l) -
        I.f.h ((inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none).val -
          (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none).val) -
        gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none +
        gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none := rfl
  -- the connectors
  have hconn : connectorSum (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
      (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
      (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
      (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω))
      (connRoute hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) γin γout) I.f.h
      (RealizedAccess.environment I o (withPhases I π ω)) none l ≤
      ((chainPairs none l).map fun pr => I.β * (∑ e ∈ connTerms L x pr.1 pr.2,
          RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω) + 2 * ε).sum :=
    connectorSum_le _ _ _ _ _ I.f.h _ (fun a b => I.β * (∑ e ∈ connTerms L x a b,
        RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω) + 2 * ε) none l
      (fun pr hpr => corrected_connRoute_le hPF hp hMoment hμ D I o t Sp v L x π ω hv γin γout
        pr.1 pr.2 (hmono pr hpr) (by linarith) (fun w => (hγin w).le) (fun w => (hγout w).le))
  rw [sum_map_mul_add_const, length_chainPairs] at hconn
  -- the tests
  have htests : (l.map fun w => correctedRoute I.f.h
      (RealizedAccess.environment I o (withPhases I π ω)) (tpf w)
      (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
      (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
      (gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))
      (gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) (some w))).sum ≤
      (l.map fun w => -(I.β * RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t)
          (sparseSite Sp v w) (withPhases I π ω)) + ε +
        (armIn hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w +
          armOut hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w)).sum :=
    List.sum_le_sum fun w hw => (htpf w hw).2
  rw [sum_map_neg_mul_add] at htests
  -- the endpoint
  have hE : RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω =
      -(Calibration.graphIncrement (Gauges.calibration hPF hp hMoment hμ I.f)
          (RealizedAccess.environment I o (withPhases I π ω))
          (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none)
          (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none) -
        I.f.h ((inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none).val -
          (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none).val) -
        gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none +
        gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none) / I.β := rfl
  have hB : I.β * RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω =
      -(Calibration.graphIncrement (Gauges.calibration hPF hp hMoment hμ I.f)
          (RealizedAccess.environment I o (withPhases I π ω))
          (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none)
          (inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none) -
        I.f.h ((inPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none).val -
          (outPt hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none).val) -
        gIn hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none +
        gOut hPF hp hMoment hμ D I o t Sp v L x (withPhases I π ω) none) := by
    rw [hE]
    field_simp
  push_cast at hconn
  linarith

end Chain

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical
