/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelClass
public import AhlbergHoffman.Strict.Roads.IntervalDefect
public import AhlbergHoffman.Strict.Calibration.Defect
import Mathlib.Tactic

/-! # Physical routes and calibration domination

Every portion is a physical forward road portion or a
physical internal tunnel path. Thus the result is an actual path.

A route is a finite list of pieces joined end to end: forward portions of roads between two
fractional occurrences and walks of the metric graph. For a calibration `B`, almost surely
EVERY route at once has cost at least the increment of the interpolated potential between its
endpoints (`ae_graphIncrement_le_routeCost`; forward road portions use the interval defect,
walks the path defect). The corrected costs (`h`-correction and gauge values at the ends)
telescope over a chain of connectors and test pieces (`corrected_chainRoute`), and the
corrected cost of a test piece `a → x`, `π`, `y → b` is `H(π) + C_{W₋}(a,x₀) + C_{W₊}(y₀,b)`
(`testPiece_corrected`). Calibration domination reads `Q_n(Π) − Δg(Π) ≥ (P_n − g)(x_end) −
(P_n − g)(x_start)`, pathwise.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- A piece of a physical route: a portion of a road between two occurrences, or a walk of
the metric graph. -/
inductive RoutePiece where
  | road (R : ParametrizedWalk) (u t : ℝ)
  | walk {x y : MetricGraphPoint} (q : MetricGraphWalk x y)

namespace RoutePiece

/-- The first point of a piece. -/
def start : RoutePiece → MetricGraphPoint
  | road R u _ => Roads.walkPointGraph R u
  | walk (x := x) _ => x

/-- The last point of a piece. -/
def finish : RoutePiece → MetricGraphPoint
  | road R _ t => Roads.walkPointGraph R t
  | walk (y := y) _ => y

/-- The physical cost of a piece. -/
def cost (env : Config) : RoutePiece → ℝ
  | road R u t => Roads.fractionalOccurrenceCost env R u t
  | walk q => (metricGraphWalkCost env q : ℝ)

/-- A road portion is traversed forward. -/
def Forward : RoutePiece → Prop
  | road _ u t => u ≤ t
  | walk _ => True

end RoutePiece

/-- A list of forward pieces joined end to end from `x` to `y`. -/
def IsRoute : MetricGraphPoint → List RoutePiece → MetricGraphPoint → Prop
  | x, [], y => x = y
  | x, p :: l, y => p.start = x ∧ p.Forward ∧ IsRoute p.finish l y

/-- The cost of a route. -/
def routeCost (env : Config) (l : List RoutePiece) : ℝ := (l.map (RoutePiece.cost env)).sum

theorem routeCost_nil (env : Config) : routeCost env [] = 0 := rfl

theorem routeCost_cons (env : Config) (p : RoutePiece) (l : List RoutePiece) :
    routeCost env (p :: l) = p.cost env + routeCost env l := by
  simp only [routeCost, List.map_cons, List.sum_cons]

theorem routeCost_append (env : Config) (l l' : List RoutePiece) :
    routeCost env (l ++ l') = routeCost env l + routeCost env l' := by
  simp only [routeCost, List.map_append, List.sum_append]

theorem isRoute_append {x y z : MetricGraphPoint} {l l' : List RoutePiece}
    (h : IsRoute x l y) (h' : IsRoute y l' z) : IsRoute x (l ++ l') z := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    subst h
    exact h'
  | cons p l ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- **Calibration domination along routes**: almost surely, for every
route at once, the increment of the interpolated potential is at most the route cost. -/
theorem ae_graphIncrement_le_routeCost {P : Measure Config} {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B) :
    ∀ᵐ env ∂P, ∀ (x y : MetricGraphPoint) (l : List RoutePiece), IsRoute x l y →
      Calibration.graphIncrement B env x y ≤ routeCost env l := by
  filter_upwards [hB.ae_pathDefect_nonneg, Roads.ae_all_intervalDefect_nonneg hB] with env hw hr
  intro x y l
  induction l generalizing x with
  | nil =>
    intro hl
    change x = y at hl
    subst hl
    simp only [Calibration.graphIncrement, sub_self, routeCost_nil, le_refl]
  | cons p l ih =>
    rintro ⟨hs, hf, hl⟩
    rw [routeCost_cons, Calibration.graphIncrement_add B env x p.finish y]
    refine add_le_add ?_ (ih _ hl)
    subst hs
    cases p with
    | road R u t =>
      have hd := hr R u t hf
      simp only [RoutePiece.start, RoutePiece.finish, RoutePiece.cost, Calibration.graphIncrement,
        Roads.graphPotential_walkPointGraph]
      simp only [Roads.intervalDefect] at hd
      linarith
    | walk q =>
      have hd := hw _ _ q
      simp only [Calibration.pathDefect] at hd
      simp only [RoutePiece.start, RoutePiece.finish, RoutePiece.cost]
      linarith

/-! ### Corrected costs and their telescoping -/

/-- The corrected cost of a route from `x` to `y`, with the gauge values `gx`, `gy` at its
ends: `Q(Π) − h(y − x) − g_y + g_x`. -/
def correctedRoute (h : Plane →L[ℝ] ℝ) (env : Config) (l : List RoutePiece)
    (x y : MetricGraphPoint) (gx gy : ℝ) : ℝ :=
  routeCost env l - h (y.val - x.val) - gy + gx

section Chain

variable {ι : Type*} (outPt inPt : Option ι → MetricGraphPoint) (gOut gIn : Option ι → ℝ)
  (conn : Option ι → Option ι → List RoutePiece) (test : ι → List RoutePiece)

/-- The route through the sites of the list `l`, starting at the port `a`: connector to the
first site, its test piece, and so on, ending at the final port `none`. -/
def chainRoute : Option ι → List ι → List RoutePiece
  | a, [] => conn a none
  | a, w :: l => conn a (some w) ++ test w ++ chainRoute (some w) l

/-- The connectors' corrected costs along the chain. -/
def connectorSum (h : Plane →L[ℝ] ℝ) (env : Config) : Option ι → List ι → ℝ
  | a, [] => correctedRoute h env (conn a none) (outPt a) (inPt none) (gOut a) (gIn none)
  | a, w :: l => correctedRoute h env (conn a (some w)) (outPt a) (inPt (some w)) (gOut a)
      (gIn (some w)) + connectorSum h env (some w) l

/-- **Telescoping of corrected costs** along a chain route. -/
theorem corrected_chainRoute (h : Plane →L[ℝ] ℝ) (env : Config) (a : Option ι) (l : List ι) :
    correctedRoute h env (chainRoute conn test a l) (outPt a) (inPt none) (gOut a) (gIn none) =
      connectorSum outPt inPt gOut gIn conn h env a l +
        (l.map fun w => correctedRoute h env (test w) (inPt (some w)) (outPt (some w))
          (gIn (some w)) (gOut (some w))).sum := by
  induction l generalizing a with
  | nil => simp only [chainRoute, connectorSum, List.map_nil, List.sum_nil, add_zero]
  | cons w l ih =>
    have hih := ih (some w)
    simp only [chainRoute, connectorSum, List.map_cons, List.sum_cons]
    simp only [correctedRoute, routeCost_append] at hih ⊢
    have hv : (inPt none).val - (outPt a).val = ((inPt (some w)).val - (outPt a).val) +
        ((outPt (some w)).val - (inPt (some w)).val) + ((inPt none).val - (outPt (some w)).val) := by
      abel
    rw [hv, map_add, map_add]
    linarith

/-- The consecutive port pairs of a chain route: `(a, w₁), (w₁, w₂), …, (w_k, none)`. -/
def chainPairs : Option ι → List ι → List (Option ι × Option ι)
  | a, [] => [(a, none)]
  | a, w :: l => (a, some w) :: chainPairs (some w) l

omit outPt inPt in
/-- A chain route is a route as soon as its consecutive connectors and its tests are. -/
theorem isRoute_chainRoute_of_pairs (outPt inPt : Option ι → MetricGraphPoint) (a : Option ι)
    (l : List ι)
    (hconn : ∀ pr ∈ chainPairs a l, IsRoute (outPt pr.1) (conn pr.1 pr.2) (inPt pr.2))
    (htest : ∀ w ∈ l, IsRoute (inPt (some w)) (test w) (outPt (some w))) :
    IsRoute (outPt a) (chainRoute conn test a l) (inPt none) := by
  induction l generalizing a with
  | nil => exact hconn (a, none) (by simp only [chainPairs, List.mem_singleton])
  | cons w l ih =>
    refine isRoute_append (isRoute_append (hconn (a, some w) (by simp only [chainPairs,
      List.mem_cons, true_or])) (htest w (List.mem_cons_self))) (ih (some w) (fun pr hpr => ?_)
      (fun w' hw' => htest w' (List.mem_cons_of_mem _ hw')))
    exact hconn pr (by simp only [chainPairs, List.mem_cons]; exact Or.inr hpr)

/-- The connectors' corrected costs are bounded by the sum of their budgets. -/
theorem connectorSum_le (h : Plane →L[ℝ] ℝ) (env : Config) (bound : Option ι → Option ι → ℝ)
    (a : Option ι) (l : List ι)
    (hb : ∀ pr ∈ chainPairs a l, correctedRoute h env (conn pr.1 pr.2) (outPt pr.1) (inPt pr.2)
      (gOut pr.1) (gIn pr.2) ≤ bound pr.1 pr.2) :
    connectorSum outPt inPt gOut gIn conn h env a l ≤
      ((chainPairs a l).map fun pr => bound pr.1 pr.2).sum := by
  induction l generalizing a with
  | nil =>
    simp only [connectorSum, chainPairs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact hb (a, none) (by simp only [chainPairs, List.mem_singleton])
  | cons w l ih =>
    simp only [connectorSum, chainPairs, List.map_cons, List.sum_cons]
    refine add_le_add (hb (a, some w) (by simp only [chainPairs, List.mem_cons, true_or]))
      (ih (some w) fun pr hpr => hb pr ?_)
    simp only [chainPairs, List.mem_cons]
    exact Or.inr hpr

omit outPt inPt gOut gIn conn test in
theorem map_snd_chainPairs (a : Option ι) (l : List ι) :
    (chainPairs a l).map Prod.snd = l.map some ++ [none] := by
  induction l generalizing a with
  | nil => rfl
  | cons w l ih => simp only [chainPairs, List.map_cons, ih, List.cons_append]

omit outPt inPt gOut gIn conn test in
theorem nodup_chainPairs (a : Option ι) {l : List ι} (hl : l.Nodup) : (chainPairs a l).Nodup := by
  apply List.Nodup.of_map Prod.snd
  rw [map_snd_chainPairs]
  refine List.nodup_append.2 ⟨hl.map (Option.some_injective ι), List.nodup_singleton _, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst hy
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
  exact Option.some_ne_none w

omit outPt inPt gOut gIn conn test in
theorem mem_chainPairs {a : Option ι} {l : List ι} {pr : Option ι × Option ι}
    (h : pr ∈ chainPairs a l) : (pr.1 = a ∨ ∃ w ∈ l, pr.1 = some w) ∧
      (pr.2 = none ∨ ∃ w ∈ l, pr.2 = some w) := by
  induction l generalizing a with
  | nil =>
    simp only [chainPairs, List.mem_singleton] at h
    subst h
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  | cons w l ih =>
    simp only [chainPairs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Or.inl rfl, Or.inr ⟨w, List.mem_cons_self, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := ih h
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | ⟨w', hw', h1⟩
        · exact Or.inr ⟨w, List.mem_cons_self, h1⟩
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', h1⟩
      · rcases h2 with h2 | ⟨w', hw', h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', h2⟩

end Chain

/-! ### The test piece (Lemma access:physical) -/

/-- The three pieces of a test: the forward attachment `a → x` on the incoming road, the
internal path `π`, and the forward attachment `y → b` on the outgoing road. -/
def testPieces {Rm Rp : ParametrizedWalk} {a b c d : ℝ} {D : Set Plane}
    (q : TunnelPath Rm Rp a b c d D) (ea eb : ℝ) : List RoutePiece :=
  [.road Rm ea q.leftOccurrence, .walk q.path, .road Rp q.rightOccurrence eb]

theorem isRoute_testPieces {Rm Rp : ParametrizedWalk} {a b c d : ℝ} {D : Set Plane}
    (q : TunnelPath Rm Rp a b c d D) {ea eb : ℝ} (hea : ea ≤ q.leftOccurrence)
    (heb : q.rightOccurrence ≤ eb) :
    IsRoute (Roads.walkPointGraph Rm ea) (testPieces q ea eb) (Roads.walkPointGraph Rp eb) :=
  ⟨rfl, hea, rfl, trivial, rfl, heb, rfl⟩

/-- **The physical identity**: the corrected cost of the forward
concatenation `a → x`, `π`, `y → b`, with the road gauges at `a` and `b`, is
`H(π) + C_{W₋}(a, x₀) + C_{W₊}(y₀, b)`, whatever the relative order of `x, x₀` and `y, y₀`. -/
theorem testPiece_corrected (h : Plane →L[ℝ] ℝ) (env : Config) {Rm Rp : ParametrizedWalk}
    (gm gp : ℝ → ℝ) (u₀ v₀ : ℝ) {a b c d : ℝ} {D : Set Plane}
    (q : TunnelPath Rm Rp a b c d D) {ea eb : ℝ} (hea : ea ≤ q.leftOccurrence)
    (heb : q.rightOccurrence ≤ eb) :
    correctedRoute h env (testPieces q ea eb) (Roads.walkPointGraph Rm ea)
        (Roads.walkPointGraph Rp eb) (gm ea) (gp eb) =
      centerLabelCost h env Rm Rp (gm u₀) (gp v₀) u₀ v₀ q +
        (P2.rawOccurrenceCost h env Rm ea u₀ - gm u₀ + gm ea) +
        (P2.rawOccurrenceCost h env Rp v₀ eb - gp eb + gp v₀) := by
  have h1 := P2.rawOccurrenceCost_eq h env Rm hea
  have h2 := P2.rawOccurrenceCost_eq h env Rp heb
  have h3 := P2.rawOccurrenceCost_add h env Rm ea u₀ q.leftOccurrence
  have h4 := P2.rawOccurrenceCost_add h env Rp q.rightOccurrence v₀ eb
  simp only [correctedRoute, testPieces, routeCost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, RoutePiece.cost, centerLabelCost, Roads.walkPointGraph]
  have hv : walkPoint Rp eb - walkPoint Rm ea = (walkPoint Rm q.leftOccurrence - walkPoint Rm ea) +
      (walkPoint Rp q.rightOccurrence - walkPoint Rm q.leftOccurrence) +
      (walkPoint Rp eb - walkPoint Rp q.rightOccurrence) := by abel
  rw [hv, map_add, map_add]
  linarith

end AhlbergHoffman.Strict.R415.Recipes.Access
