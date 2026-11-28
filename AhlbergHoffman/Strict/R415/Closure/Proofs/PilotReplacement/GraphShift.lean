/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.LinkData
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.Reindex
import Mathlib.Tactic

/-! # Translating crossings

Lattice translations of metric-graph points, steps and walks (`translateWalk`), with the walk cost
in the shifted environment (`walkCost_translate`) and the translated segments. Raw costs and
interpolated gauges of a translated road with the same clock (`rawOccurrenceCost_translate`,
`interpolatedGauge_translate`). `CrossingShift` records two crossing data whose walls differ by a
lattice translation `z` and whose coordinates differ by constants `(A, B)`; such data have equal
crossing infima in environments differing by `Shape.shift z` (`CrossingShift.infOf_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The metric graph under lattice translations -/

theorem grid_adj_add {u v : ℤ × ℤ} (h : grid.Adj u v) (z : ℤ × ℤ) : grid.Adj (u + z) (v + z) := by
  have := (Bridge.shiftIso z).map_adj_iff.mpr h
  simpa only [Bridge.shiftIso_apply] using this

/-- Translation of a metric-graph point by a lattice vector. -/
def translatePoint (z : ℤ × ℤ) (x : MetricGraphPoint) : MetricGraphPoint :=
  ⟨x.1 + toPlane z, by
    obtain ⟨u, v, huv, hx⟩ := x.2
    refine ⟨u + z, v + z, grid_adj_add huv z, ?_⟩
    rw [R418.toPlane_add, R418.toPlane_add, add_comm (toPlane u), add_comm (toPlane v),
      add_comm x.1]
    exact (mem_segment_translate ℝ (toPlane z)).mpr hx⟩

theorem translatePoint_val (z : ℤ × ℤ) (x : MetricGraphPoint) :
    (translatePoint z x).1 = x.1 + toPlane z := rfl

/-- Translation of one edge traversal. -/
def translateStep (z : ℤ × ℤ) {x y : MetricGraphPoint} (s : MetricGraphStep x y) :
    MetricGraphStep (translatePoint z x) (translatePoint z y) where
  startVertex := s.startVertex + z
  endVertex := s.endVertex + z
  adjacent := grid_adj_add s.adjacent z
  startFraction := s.startFraction
  endFraction := s.endFraction
  start_eq := by
    rw [translatePoint_val, s.start_eq, R418.toPlane_add, R418.toPlane_add]
    module
  end_eq := by
    rw [translatePoint_val, s.end_eq, R418.toPlane_add, R418.toPlane_add]
    module

/-- Translation of a metric-graph walk. -/
def translateWalk (z : ℤ × ℤ) : {x y : MetricGraphPoint} → MetricGraphWalk x y →
    MetricGraphWalk (translatePoint z x) (translatePoint z y)
  | _, _, .nil _ => .nil _
  | _, _, .cons s t => .cons (translateStep z s) (translateWalk z t)

theorem edgeShift_mk (z : ℤ × ℤ) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    Bridge.edgeShift z ⟨s(u, v), h⟩ = ⟨s(u + z, v + z), grid_adj_add h z⟩ := by
  apply Subtype.ext
  rw [Bridge.coe_edgeShift]
  rfl

theorem stepCost_translate (env : Config) (z : ℤ × ℤ) {x y : MetricGraphPoint}
    (s : MetricGraphStep x y) :
    metricGraphStepCost env (translateStep z s) = metricGraphStepCost (Shape.shift z env) s := by
  unfold metricGraphStepCost
  rw [Shape.shift_apply_apply, edgeShift_mk]
  rfl

theorem walkCost_translate (env : Config) (z : ℤ × ℤ) {x y : MetricGraphPoint}
    (p : MetricGraphWalk x y) :
    metricGraphWalkCost env (translateWalk z p) = metricGraphWalkCost (Shape.shift z env) p := by
  induction p with
  | nil x => rfl
  | cons s t ih =>
    simp only [translateWalk, metricGraphWalkCost, stepCost_translate, ih]

theorem segments_translate (z : ℤ × ℤ) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    Links.segments (translateWalk z p) =
      (Links.segments p).map (fun s => (s.1 + toPlane z, s.2 + toPlane z)) := by
  induction p with
  | nil x => rfl
  | cons s t ih =>
    simp only [translateWalk, Links.segments, ih, List.map_cons, translatePoint_val]

/-- A walk with its endpoints replaced by equal points. -/
def copyWalk {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y) (hx : x = x') (hy : y = y') :
    MetricGraphWalk x' y' := hx ▸ hy ▸ p

theorem walkCost_copy (env : Config) {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') :
    metricGraphWalkCost env (copyWalk p hx hy) = metricGraphWalkCost env p := by
  subst hx hy
  rfl

theorem segments_copy {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') : Links.segments (copyWalk p hx hy) = Links.segments p := by
  subst hx hy
  rfl

theorem segmentPoint_translate (s : Plane × Plane) (Z : Plane) (θ : unitInterval) :
    Links.segmentPoint (s.1 + Z, s.2 + Z) θ = Links.segmentPoint s θ + Z := by
  simp only [Links.segmentPoint]
  module

/-- The segments of a translated and copied walk, entry by entry. -/
theorem segments_get_translate (z : ℤ × ℤ) {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : translatePoint z x = x') (hy : translatePoint z y = y')
    (i : Fin (Links.segments (copyWalk (translateWalk z p) hx hy)).length) :
    ∃ i₀ : Fin (Links.segments p).length, i₀.val = i.val ∧
      (Links.segments (copyWalk (translateWalk z p) hx hy)).get i =
        (((Links.segments p).get i₀).1 + toPlane z, ((Links.segments p).get i₀).2 + toPlane z) := by
  have hL : Links.segments (copyWalk (translateWalk z p) hx hy) =
      (Links.segments p).map (fun s => (s.1 + toPlane z, s.2 + toPlane z)) := by
    rw [segments_copy, segments_translate]
  have hlen : (Links.segments (copyWalk (translateWalk z p) hx hy)).length =
      (Links.segments p).length := by
    rw [hL, List.length_map]
  have hlt : i.val < (Links.segments p).length := i.isLt.trans_eq hlen
  refine ⟨⟨i.val, hlt⟩, rfl, ?_⟩
  rw [List.get_of_eq hL]
  simp only [List.get_eq_getElem, List.getElem_map]

/-! ### Roads translated with the same clock -/

theorem walkPoint_translate {V W : ParametrizedWalk} (z : ℤ × ℤ) (hv : ∀ i, V.1.1 i = W.1.1 i + z)
    (u : ℝ) : walkPoint V u = walkPoint W u + toPlane z := by
  simp only [walkPoint, hv, R418.toPlane_add]
  module

theorem walkPointGraph_translate {V W : ParametrizedWalk} (z : ℤ × ℤ)
    (hv : ∀ i, V.1.1 i = W.1.1 i + z) (u : ℝ) :
    translatePoint z (Roads.walkPointGraph W u) = Roads.walkPointGraph V u := by
  apply Subtype.ext
  change walkPoint W u + toPlane z = walkPoint V u
  rw [walkPoint_translate z hv]

theorem rawOccurrenceCost_translate (h : Plane →L[ℝ] ℝ) (env : Config) {V W : ParametrizedWalk}
    (z : ℤ × ℤ) (hv : ∀ i, V.1.1 i = W.1.1 i + z) (a b : ℝ) :
    P2.rawOccurrenceCost h env V a b = P2.rawOccurrenceCost h (Shape.shift z env) W a b := by
  have := rawOccurrenceCost_reindex' h env (R := V) (S := W) 0 z
    (fun j => by rw [add_zero]; exact hv j) a b
  simpa only [Int.cast_zero, add_zero] using this

theorem correctedPeriod_translate (h : Plane →L[ℝ] ℝ) (env : Config) {V W : ParametrizedWalk}
    (z : ℤ × ℤ) (hv : ∀ i, V.1.1 i = W.1.1 i + z) (hc : V.1.2 = W.1.2) (g : ℤ → ℝ) (i : ℤ) :
    P2.correctedPeriod h env V g i = P2.correctedPeriod h (Shape.shift z env) W g i := by
  have := correctedPeriod_reindex h env (R := V) (S := W) 0 z 0
    (fun j => by rw [add_zero]; exact hv j)
    (fun t => by simp only [Int.cast_zero, add_zero, hc]) g g (fun K => by rw [add_zero]) i
  simpa only [add_zero] using this

theorem interpolatedGauge_translate (h : Plane →L[ℝ] ℝ) (env : Config) {V W : ParametrizedWalk}
    (z : ℤ × ℤ) (hv : ∀ i, V.1.1 i = W.1.1 i + z) (hc : V.1.2 = W.1.2) (g : ℤ → ℝ) (u : ℝ) :
    P2.interpolatedGauge h env V g u = P2.interpolatedGauge h (Shape.shift z env) W g u := by
  have hcut : cutParameter V = cutParameter W := by
    funext t
    simp only [cutParameter, hc]
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, hc, hcut,
    rawOccurrenceCost_translate h env z hv, correctedPeriod_translate h env z hv hc]

/-! ### Translated crossing data -/

/-- Two crossing data: walls `V = W + z` with the same clocks, coordinates of `w'` at `q + z`
equal to those of `w` at `q` plus `(A, B)`, the strip moved by `A` and the row by `B`. -/
structure CrossingShift (I : Run P p S) (w w' : WorldKey) (j j' : ℤ) (row row' : ℝ)
    (W₀ W₁ V₀ V₁ : ParametrizedWalk) (z : ℤ × ℤ) (A B : ℝ) : Prop where
  hv₀ : ∀ i, V₀.1.1 i = W₀.1.1 i + z
  hv₁ : ∀ i, V₁.1.1 i = W₁.1.1 i + z
  hc₀ : V₀.1.2 = W₀.1.2
  hc₁ : V₁.1.2 = W₁.1.2
  hcoord : ∀ q, Links.coordinates I w' (q + toPlane z) =
    ((Links.coordinates I w q).1 + A, (Links.coordinates I w q).2 + B)
  hcol : Links.columnCoordinate I w' j' * (1 - (I.plan.g.s : ℝ)^2) =
    Links.columnCoordinate I w j * (1 - (I.plan.g.s : ℝ)^2) + A
  hrow : row' = row + B

namespace CrossingShift

variable {I : Run P p S} {w w' : WorldKey} {j j' : ℤ} {row row' : ℝ}
  {W₀ W₁ V₀ V₁ : ParametrizedWalk} {z : ℤ × ℤ} {A B : ℝ} {c₀ c₁ : ℝ}

theorem coord_fst (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) (q : Plane) :
    (Links.coordinates I w' (q + toPlane z)).1 = (Links.coordinates I w q).1 + A := by
  rw [hs.hcoord]

theorem coord_snd (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) (q : Plane) :
    (Links.coordinates I w' (q + toPlane z)).2 - row' = (Links.coordinates I w q).2 - row := by
  rw [hs.hcoord, hs.hrow]
  ring

theorem strip_shift (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) {q : Plane}
    (h : Links.columnCoordinate I w j * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I w q).1 ∧
      (Links.coordinates I w q).1 ≤
        (Links.columnCoordinate I w j + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20) :
    Links.columnCoordinate I w' j' * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I w' (q + toPlane z)).1 ∧
      (Links.coordinates I w' (q + toPlane z)).1 ≤
        (Links.columnCoordinate I w' j' + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20 := by
  rw [add_mul, one_mul, hs.coord_fst, hs.hcol]
  rw [add_mul, one_mul] at h
  constructor <;> linarith [h.1, h.2]

/-- The translated crossing. -/
def map (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) : CrossingOf I w' j' row' V₀ V₁ c₀ c₁ where
  leftOccurrence := c.leftOccurrence
  rightOccurrence := c.rightOccurrence
  left_window := by rw [hs.hc₀]; exact c.left_window
  right_window := by rw [hs.hc₁]; exact c.right_window
  path := copyWalk (translateWalk z c.path) (walkPointGraph_translate z hs.hv₀ _)
    (walkPointGraph_translate z hs.hv₁ _)
  endpoint_band := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [walkPoint_translate z hs.hv₀, hs.coord_snd]
      exact c.endpoint_band _ (by simp)
    · rw [walkPoint_translate z hs.hv₁, hs.coord_snd]
      exact c.endpoint_band _ (by simp)
  endpoint_strip := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [walkPoint_translate z hs.hv₀]
      exact hs.strip_shift (c.endpoint_strip _ (by simp))
    · rw [walkPoint_translate z hs.hv₁]
      exact hs.strip_shift (c.endpoint_strip _ (by simp))
  endpoint_drawdown := by
    rw [walkPoint_translate z hs.hv₀, walkPoint_translate z hs.hv₁, hs.coord_fst, hs.coord_fst]
    linarith [c.endpoint_drawdown]
  band := by
    intro i θ
    obtain ⟨i₀, -, hi⟩ := segments_get_translate z c.path _ _ i
    rw [hi, segmentPoint_translate, hs.coord_snd]
    exact c.band i₀ θ
  strip := by
    intro i θ
    obtain ⟨i₀, -, hi⟩ := segments_get_translate z c.path _ _ i
    rw [hi, segmentPoint_translate]
    exact hs.strip_shift (c.strip i₀ θ)
  drawdown := by
    intro i k θ φ hik
    obtain ⟨i₀, hi₀, hi⟩ := segments_get_translate z c.path _ _ i
    obtain ⟨k₀, hk₀, hk⟩ := segments_get_translate z c.path _ _ k
    rw [hi, hk, segmentPoint_translate, segmentPoint_translate, hs.coord_fst, hs.coord_fst]
    have hik₀ : i₀.val < k₀.val ∨ (i₀ = k₀ ∧ θ ≤ φ) := by
      rcases hik with h | ⟨h, hθ⟩
      · left; omega
      · right
        refine ⟨Fin.ext ?_, hθ⟩
        rw [hi₀, hk₀, h]
    linarith [c.drawdown i₀ k₀ θ φ hik₀]

theorem cost_map (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) {env env' : Config}
    (henv : env = Shape.shift z env') (g₀ g₁ : ℤ → ℝ) (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    costOf I w' j' row' env' g₀ g₁ V₀ V₁ c₀ c₁ (hs.map c) =
      costOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ c := by
  subst henv
  simp only [costOf, map, walkCost_copy, walkCost_translate,
    rawOccurrenceCost_translate I.f.h env' z hs.hv₀, rawOccurrenceCost_translate I.f.h env' z hs.hv₁,
    interpolatedGauge_translate I.f.h env' z hs.hv₀ hs.hc₀,
    interpolatedGauge_translate I.f.h env' z hs.hv₁ hs.hc₁,
    walkPoint_translate z hs.hv₀, walkPoint_translate z hs.hv₁, add_sub_add_right_eq_sub]

theorem infOf_le (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) {env env' : Config}
    (henv : env = Shape.shift z env') (g₀ g₁ : ℤ → ℝ) :
    infOf I w' j' row' env' g₀ g₁ V₀ V₁ c₀ c₁ ≤ infOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ := by
  unfold infOf
  refine le_iInf fun c => ?_
  rw [← hs.cost_map henv g₀ g₁ c]
  exact iInf_le (fun c' => (costOf I w' j' row' env' g₀ g₁ V₀ V₁ c₀ c₁ c' : EReal)) (hs.map c)

theorem symm (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) :
    CrossingShift I w' w j' j row' row V₀ V₁ W₀ W₁ (-z) (-A) (-B) where
  hv₀ i := by rw [hs.hv₀]; abel
  hv₁ i := by rw [hs.hv₁]; abel
  hc₀ := hs.hc₀.symm
  hc₁ := hs.hc₁.symm
  hcoord q := by
    have h := hs.hcoord (q + toPlane (-z))
    rw [R418.toPlane_neg, neg_add_cancel_right] at h
    rw [h, R418.toPlane_neg]
    apply Prod.ext <;> simp only <;> ring
  hcol := by linarith [hs.hcol]
  hrow := by rw [hs.hrow]; ring

/-- **Translated crossing data have equal infima.** -/
theorem infOf_eq (hs : CrossingShift I w w' j j' row row' W₀ W₁ V₀ V₁ z A B) {env env' : Config}
    (henv : env = Shape.shift z env') (g₀ g₁ : ℤ → ℝ) :
    infOf I w' j' row' env' g₀ g₁ V₀ V₁ c₀ c₁ = infOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ := by
  refine le_antisymm (hs.infOf_le henv g₀ g₁) (hs.symm.infOf_le ?_ g₀ g₁)
  rw [henv, Shape.shift_shift, add_neg_cancel, Shape.shift_zero]

end CrossingShift

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
