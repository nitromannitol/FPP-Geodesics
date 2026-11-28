/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalMeasurable
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Cover
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Fractional
public import AhlbergHoffman.Strict.MI.MetricGraph.Geometry
import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Measurability of the localized vertex-ended link selection

This follows `Closure/Proofs/PilotOutput/SelectedCode.lean`:
the first-minimizer measurability over a countable code space, the closed-constraint description of
vertex-ended crossings and the measurability of eligibility are copied unchanged (the selection's
eligibility does not depend on the costs). The localized cost of an eligible code is the localized
reduced cost (the two raw wall arms and the signed lattice walk, read on the link box) plus the two
local center gauges, common to all codes (`localVertexCost_eq`).

* `firstMinimum_eq_some_iff`, `measurableSet_firstMinimum_eq`: the first minimizer over a
  countable code space is a measurable selection as soon as eligibility is measurable and the
  costs of eligible codes are a measurable function plus a common (not necessarily measurable)
  term.
* `vertexCrossing_iff`: a vertex-ended crossing with integer occurrences `a, b` and support `vs`
  exists exactly when `vs` is the support of a lattice walk between the two wall vertices and the
  finite route data satisfy the closed crossing constraints `LinkCoding.AdmissibleState`.
* `walkCost_of_segments`: a metric-graph walk whose ordered segments are those of a lattice walk
  has the cost of that lattice walk.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes

/-! ### First minimizers over a countable code space -/

section FirstMinimum

variable {ι : Type*} [Encodable ι]

theorem firstMinimum_eq_some_iff {e : ι → Prop} {c : ι → ℝ} {i : ι} :
    Recipes.Output.firstMinimum e c = some i ↔
      e i ∧ (∀ k, e k → c i ≤ c k) ∧
        ∀ k, e k → c k = c i → Encodable.encode i ≤ Encodable.encode k := by
  constructor
  · intro h
    unfold Recipes.Output.firstMinimum at h
    split_ifs at h with hex
    exact hex.choose_spec.2 i h
  · rintro ⟨hi, hmin, hfirst⟩
    have hq : Deterministic.Slots.IsFirstMinimum e c (some i) := by
      refine ⟨⟨fun h => (Option.some_ne_none i h).elim, fun h => (h ⟨i, hi⟩).elim⟩, ?_⟩
      intro k hk
      cases Option.some_injective _ hk
      exact ⟨hi, hmin, hfirst⟩
    exact (Recipes.Output.firstMinimum_spec ⟨_, hq⟩).unique hq

/-- **Measurability of a first minimizer.** Eligibility is measurable, and on eligible codes the
cost is a measurable function `A` plus a term `G` common to all codes. -/
theorem measurableSet_firstMinimum_eq {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → ι → Prop} {c : Ω → ι → ℝ} (A : Ω → ι → ℝ) (G : Ω → ℝ)
    (he : ∀ i, MeasurableSet {ω | e ω i}) (hA : ∀ i, Measurable fun ω => A ω i)
    (hc : ∀ ω i, e ω i → c ω i = A ω i + G ω) (κ : Option ι) :
    MeasurableSet {ω | Recipes.Output.firstMinimum (e ω) (c ω) = κ} := by
  have hsome (i : ι) :
      MeasurableSet {ω | Recipes.Output.firstMinimum (e ω) (c ω) = some i} := by
    have hset : {ω | Recipes.Output.firstMinimum (e ω) (c ω) = some i} =
        {ω | e ω i} ∩ ((⋂ k, ({ω | e ω k}ᶜ ∪ {ω | A ω i ≤ A ω k})) ∩
          ⋂ k, (({ω | e ω k}ᶜ ∪ {ω | A ω k = A ω i}ᶜ) ∪
            {_ω | Encodable.encode i ≤ Encodable.encode k})) := by
      ext ω
      simp only [mem_ofPred_eq, firstMinimum_eq_some_iff, mem_inter_iff, mem_iInter, mem_union,
        mem_compl_iff]
      constructor
      · rintro ⟨hi, hmin, hfirst⟩
        refine ⟨hi, fun k => ?_, fun k => ?_⟩
        · by_cases hk : e ω k
          · right
            have h := hmin k hk
            rw [hc ω i hi, hc ω k hk] at h
            linarith
          · exact Or.inl hk
        · by_cases hk : e ω k
          · by_cases heq : A ω k = A ω i
            · exact Or.inr (hfirst k hk (by rw [hc ω k hk, hc ω i hi, heq]))
            · exact Or.inl (Or.inr heq)
          · exact Or.inl (Or.inl hk)
      · rintro ⟨hi, hmin, hfirst⟩
        refine ⟨hi, fun k hk => ?_, fun k hk hck => ?_⟩
        · rcases hmin k with h | h
          · exact (h hk).elim
          · rw [hc ω i hi, hc ω k hk]
            linarith
        · rcases hfirst k with (h | h) | h
          · exact (h hk).elim
          · rw [hc ω k hk, hc ω i hi] at hck
            exact (h (by linarith)).elim
          · exact h
    rw [hset]
    refine (he i).inter ((MeasurableSet.iInter fun k => ?_).inter (MeasurableSet.iInter fun k => ?_))
    · exact (he k).compl.union (measurableSet_le (hA i) (hA k))
    · exact ((he k).compl.union (measurableSet_eq_fun (hA k) (hA i)).compl).union
        (MeasurableSet.const _)
  cases κ with
  | some i => exact hsome i
  | none =>
    have hset : {ω | Recipes.Output.firstMinimum (e ω) (c ω) = none} =
        (⋃ i, {ω | Recipes.Output.firstMinimum (e ω) (c ω) = some i})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h i hi
        rw [h] at hi
        exact (Option.some_ne_none i hi.symm).elim
      · intro h
        cases hq : Recipes.Output.firstMinimum (e ω) (c ω) with
        | none => rfl
        | some i => exact (h i hq).elim
    rw [hset]
    exact (MeasurableSet.iUnion hsome).compl

end FirstMinimum

/-! ### Lattice walks as metric-graph walks -/

/-- The plane segments between consecutive vertices of a vertex list. -/
def listSegments : List (ℤ × ℤ) → List (Plane × Plane)
  | x :: y :: rest => (toPlane x, toPlane y) :: listSegments (y :: rest)
  | _ => []

theorem walkSegments_eq_listSegments {x y : ℤ × ℤ} (q : grid.Walk x y) :
    Closure.Output.walkSegments q = listSegments q.support := by
  induction q with
  | nil => rfl
  | @cons u v w hadj q ih =>
    have hs : q.support = v :: q.support.tail := (SimpleGraph.Walk.cons_tail_support q).symm
    rw [SimpleGraph.Walk.support_cons, hs, listSegments, ← hs, ← ih]
    rfl

theorem segments_liftWalk {u v : ℤ × ℤ} (q : grid.Walk u v) :
    Links.segments (MetricGraph.liftWalk q) = Closure.Output.walkSegments q := by
  induction q with
  | nil => rfl
  | cons h q ih =>
    change _ :: Links.segments (MetricGraph.liftWalk q) = _
    rw [ih]
    rfl

theorem segments_copyGraphWalk {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') :
    Links.segments (Deterministic.Slots.copyGraphWalk p hx hy) = Links.segments p := by
  cases hx
  cases hy
  rfl

theorem toPlane_ne_of_adj {u v : ℤ × ℤ} (h : grid.Adj u v) : toPlane u ≠ toPlane v :=
  fun he => h.ne (MetricGraph.toPlane_injective he)

theorem fraction_eq_zero {a b : ℤ × ℤ} (hab : toPlane a ≠ toPlane b) {t : ℝ}
    (h : toPlane a = (1 - t) • toPlane a + t • toPlane b) : t = 0 := by
  have h' : t • (toPlane b - toPlane a) = 0 := by
    have h2 : (1 - t) • toPlane a + t • toPlane b - toPlane a = 0 := by rw [← h, sub_self]
    rw [← h2]
    module
  rcases smul_eq_zero.mp h' with h0 | h0
  · exact h0
  · exact (hab (sub_eq_zero.mp h0).symm).elim

theorem fraction_eq_one {a b : ℤ × ℤ} (hab : toPlane a ≠ toPlane b) {t : ℝ}
    (h : toPlane b = (1 - t) • toPlane a + t • toPlane b) : t = 1 := by
  have h' : (1 - t) • (toPlane a - toPlane b) = 0 := by
    have h2 : (1 - t) • toPlane a + t • toPlane b - toPlane b = 0 := by rw [← h, sub_self]
    rw [← h2]
    module
  rcases smul_eq_zero.mp h' with h0 | h0
  · linarith
  · exact (hab (sub_eq_zero.mp h0)).elim

/-- A metric-graph step between two adjacent lattice vertices traverses their whole edge. -/
theorem stepCost_of_vertices (env : Config) {x y : MetricGraphPoint} (s : MetricGraphStep x y)
    {u v : ℤ × ℤ} (huv : grid.Adj u v) (hx : x.val = toPlane u) (hy : y.val = toPlane v) :
    metricGraphStepCost env s = env ⟨s(u, v), huv⟩ := by
  have hne := toPlane_ne_of_adj s.adjacent
  have hmem (t : unitInterval) : (1 - (t : ℝ)) • toPlane s.startVertex +
      (t : ℝ) • toPlane s.endVertex ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) :=
    ⟨1 - (t : ℝ), t, by linarith [t.2.2], t.2.1, by ring, rfl⟩
  have hu : toPlane u ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) := by
    rw [← hx, s.start_eq]
    exact hmem _
  have hv : toPlane v ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) := by
    rw [← hy, s.end_eq]
    exact hmem _
  have hs0 := hx.symm.trans s.start_eq
  have ht0 := hy.symm.trans s.end_eq
  have hne' := huv.ne
  unfold metricGraphStepCost
  rcases (MetricGraph.vertex_mem_segment_iff s.adjacent).mp hu with rfl | rfl <;>
    rcases (MetricGraph.vertex_mem_segment_iff s.adjacent).mp hv with rfl | rfl
  · exact (hne' rfl).elim
  · rw [fraction_eq_zero hne hs0, fraction_eq_one hne ht0]
    simp
  · rw [fraction_eq_one hne hs0, fraction_eq_zero hne ht0]
    simp only [zero_sub, nnnorm_neg, nnnorm_one, one_mul]
    exact congrArg env (Subtype.ext Sym2.eq_swap)
  · exact (hne' rfl).elim

/-- A metric-graph walk with the ordered segments of a lattice walk has its cost. -/
theorem walkCost_of_segments (env : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    ∀ {u v : ℤ × ℤ} (q : grid.Walk u v),
      Links.segments p = Closure.Output.walkSegments q →
        metricGraphWalkCost env p = walkCost env q := by
  induction p with
  | nil x =>
    intro u v q hq
    cases q with
    | nil => rfl
    | cons h q => exact absurd hq.symm (List.cons_ne_nil _ _)
  | @cons x y z step tail ih =>
    intro u v q hq
    cases q with
    | nil => exact absurd hq (List.cons_ne_nil _ _)
    | @cons _ w _ h q =>
      have hq' : (x.val, y.val) :: Links.segments tail =
          (toPlane u, toPlane w) :: Closure.Output.walkSegments q := hq
      obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp hq'
      obtain ⟨hx, hy⟩ := Prod.mk.inj h1
      change metricGraphStepCost env step + metricGraphWalkCost env tail = walkCost env (.cons h q)
      rw [stepCost_of_vertices env step h hx hy, ih q h2]
      rfl

/-! ### Vertex-ended crossings as closed conditions on finite data -/

section Crossings

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The route data of a vertex-ended crossing with integer occurrences `a, b` and support `vs`:
the two clock differences, the attachment points and the ordered segments. -/
def vertexState (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (a b : ℤ)
    (vs : List (ℤ × ℤ)) : Recipes.Integrator.LinkCoding.RouteState (listSegments vs).length :=
  (((Links.wall I w j ω).1.2 a - (Links.wall I w j ω).1.2 (Links.center I w j row ω),
      (Links.wall I w (j + 1) ω).1.2 b -
        (Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) row ω)),
    (walkPoint (Links.wall I w j ω) a, walkPoint (Links.wall I w (j + 1) ω) b),
    (listSegments vs).get)

theorem exists_crossing_of_admissible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (ω : I.Ω) (a b : ℤ) (vs : List (ℤ × ℤ))
    (q : grid.Walk ((Links.wall I w j ω).1.1 a) ((Links.wall I w (j + 1) ω).1.1 b))
    (hq : q.support = vs)
    (h : Recipes.Integrator.LinkCoding.AdmissibleState I w j row
      (vertexState I w j row ω a b vs)) :
    ∃ c : Links.Crossing I w j row ω, c.leftOccurrence = a ∧ c.rightOccurrence = b ∧
      Links.segments c.path = Closure.Output.walkSegments q := by
  let r := Deterministic.Slots.copyGraphWalk (MetricGraph.liftWalk q)
    (Roads.walkPointGraph_int (Links.wall I w j ω) a).symm
    (Roads.walkPointGraph_int (Links.wall I w (j + 1) ω) b).symm
  have hr : Links.segments r = Closure.Output.walkSegments q := by
    rw [segments_copyGraphWalk, segments_liftWalk]
  have he : Links.segments r = List.ofFn (vertexState I w j row ω a b vs).2.2 := by
    rw [hr, walkSegments_eq_listSegments, hq]
    exact (List.ofFn_get _).symm
  have hi : (Links.segments r).length = (listSegments vs).length := by
    rw [he, List.length_ofFn]
  refine ⟨{
    leftOccurrence := a
    rightOccurrence := b
    left_window := h.1
    right_window := h.2.1
    path := r
    endpoint_band := h.2.2.2.1
    endpoint_strip := h.2.2.2.2.1
    endpoint_drawdown := h.2.2.2.2.2.1
    band := fun i θ => by
      rw [Recipes.Integrator.LinkCoding.get_eq_ofFn he i]
      exact h.2.2.2.2.2.2.1 (Fin.cast hi i) θ
    strip := fun i θ => by
      rw [Recipes.Integrator.LinkCoding.get_eq_ofFn he i]
      exact h.2.2.2.2.2.2.2.1 (Fin.cast hi i) θ
    drawdown := fun i k θ φ hik => by
      rw [Recipes.Integrator.LinkCoding.get_eq_ofFn he i,
        Recipes.Integrator.LinkCoding.get_eq_ofFn he k]
      exact h.2.2.2.2.2.2.2.2 (Fin.cast hi i) (Fin.cast hi k) θ φ
        (hik.imp id (fun h' => ⟨congrArg (Fin.cast hi) h'.1, h'.2⟩)) }, rfl, rfl, hr⟩

theorem vertexCrossing_iff (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (a b : ℤ) (vs : List (ℤ × ℤ)) :
    Closure.Output.VertexCrossing I w j row ω a b vs ↔
      (∃ q : grid.Walk ((Links.wall I w j ω).1.1 a) ((Links.wall I w (j + 1) ω).1.1 b),
        q.support = vs) ∧
        Recipes.Integrator.LinkCoding.AdmissibleState I w j row
          (vertexState I w j row ω a b vs) := by
  constructor
  · rintro ⟨q, c, hq, ha, hb, hseg⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    have he : List.ofFn (listSegments vs).get = Links.segments c.path := by
      rw [List.ofFn_get, hseg, walkSegments_eq_listSegments, hq]
    have h := Recipes.Integrator.LinkCoding.admissibleState_of_crossing c _ he
    rw [ha, hb] at h
    exact h
  · rintro ⟨⟨q, hq⟩, h⟩
    obtain ⟨c, ha, hb, hseg⟩ := exists_crossing_of_admissible I w j row ω a b vs q hq h
    exact ⟨q, c, hq, ha, hb, hseg⟩

theorem measurable_vertexState (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (a b : ℤ)
    (vs : List (ℤ × ℤ)) : Measurable (fun ω => vertexState I w j row ω a b vs) := by
  have hL := Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w j)
  have hR := Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w (j + 1))
  have hcL := (Recipes.Primary.measurable_clock hL (measurable_const (a := ((a : ℤ) : ℝ)))).sub
    (Recipes.Primary.measurable_clock hL
      (Recipes.Integrator.LinkCoding.measurable_center I w j row))
  have hcR := (Recipes.Primary.measurable_clock hR (measurable_const (a := ((b : ℤ) : ℝ)))).sub
    (Recipes.Primary.measurable_clock hR
      (Recipes.Integrator.LinkCoding.measurable_center I w (j + 1) row))
  have hx := P1.measurable_walkPoint.comp (hL.prodMk (measurable_const (a := ((a : ℤ) : ℝ))))
  have hy := P1.measurable_walkPoint.comp (hR.prodMk (measurable_const (a := ((b : ℤ) : ℝ))))
  exact (hcL.prodMk hcR).prodMk ((hx.prodMk hy).prodMk measurable_const)

theorem measurableSet_vertexCrossing (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (a b : ℤ) (vs : List (ℤ × ℤ)) :
    MeasurableSet {ω | Closure.Output.VertexCrossing I w j row ω a b vs} := by
  have hset : {ω | Closure.Output.VertexCrossing I w j row ω a b vs} =
      (fun ω => ((Links.wall I w j ω).1.1 a, (Links.wall I w (j + 1) ω).1.1 b)) ⁻¹'
          {z : (ℤ × ℤ) × (ℤ × ℤ) | ∃ q : grid.Walk z.1 z.2, q.support = vs} ∩
        (fun ω => vertexState I w j row ω a b vs) ⁻¹'
          {d | Recipes.Integrator.LinkCoding.AdmissibleState I w j row d} := by
    ext ω
    exact vertexCrossing_iff I w j row ω a b vs
  rw [hset]
  have hL := Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w j)
  have hR := Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w (j + 1))
  have hm : Measurable fun ω => ((Links.wall I w j ω).1.1 a, (Links.wall I w (j + 1) ω).1.1 b) :=
    (Recipes.Primary.measurable_vertex hL measurable_const).prodMk
      (Recipes.Primary.measurable_vertex hR measurable_const)
  exact (hm (Set.to_countable _).measurableSet).inter
    (measurable_vertexState I w j row a b vs
      (Recipes.Integrator.LinkCoding.isClosed_admissibleState I w j row _).measurableSet)

theorem measurable_leftBase (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (Closure.Output.leftBase I w j row) :=
  Int.measurable_floor.comp (Recipes.Integrator.LinkCoding.measurable_center I w j row)

theorem measurable_rightBase (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (Closure.Output.rightBase I w j row) :=
  Int.measurable_floor.comp (Recipes.Integrator.LinkCoding.measurable_center I w (j + 1) row)

theorem measurable_baseVertex (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (Closure.Output.baseVertex I w j row) :=
  Recipes.Primary.measurable_vertex (Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w j))
    (measurable_leftBase I w j row)

theorem measurableSet_vertexEligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (κ : Closure.Output.RelCode) :
    MeasurableSet {ω | Closure.Output.VertexEligible I w j row ω κ} := by
  have hset : {ω | Closure.Output.VertexEligible I w j row ω κ} =
      ⋃ (a : ℤ) (b : ℤ) (v : ℤ × ℤ),
        ((Closure.Output.leftBase I w j row ⁻¹' {a} ∩
            Closure.Output.rightBase I w j row ⁻¹' {b}) ∩
          Closure.Output.baseVertex I w j row ⁻¹' {v}) ∩
        {ω | Closure.Output.VertexCrossing I w j row ω (a + κ.1) (b + κ.2.1)
          (κ.2.2.map (· + v))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨Closure.Output.leftBase I w j row ω, Closure.Output.rightBase I w j row ω,
        Closure.Output.baseVertex I w j row ω, ⟨⟨rfl, rfl⟩, rfl⟩, h⟩
    · rintro ⟨a, b, v, ⟨⟨ha, hb⟩, hv⟩, h⟩
      subst ha hb hv
      exact h
  rw [hset]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun v => ?_
  exact (((measurable_leftBase I w j row (measurableSet_singleton a)).inter
    (measurable_rightBase I w j row (measurableSet_singleton b))).inter
      (measurable_baseVertex I w j row (measurableSet_singleton v))).inter
    (measurableSet_vertexCrossing I w j row _ _ _)

/-- The crossing-dependent part of the localized cost of a relative code: the two raw wall arms and
the signed lattice walk, read on the link box, without the two center gauges. -/
def localReducedCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (κ : Closure.Output.RelCode) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Closure.Improvement.maskedEnvironment I w
      (Closure.Improvement.linkBox I w j row) ω) (Links.wall I w j ω)
      (Links.center I w j row ω) ((Closure.Output.absCode I w j row ω κ).1 : ℝ) +
    (Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment I w
        (Closure.Improvement.linkBox I w j row) ω)
        (Closure.Output.absCode I w j row ω κ).2.2 -
      I.f.h (walkPoint (Links.wall I w (j + 1) ω)
          ((Closure.Output.absCode I w j row ω κ).2.1 : ℝ) -
        walkPoint (Links.wall I w j ω) ((Closure.Output.absCode I w j row ω κ).1 : ℝ))) +
    P2.rawOccurrenceCost I.f.h (Closure.Improvement.maskedEnvironment I w
      (Closure.Improvement.linkBox I w j row) ω) (Links.wall I w (j + 1) ω)
      ((Closure.Output.absCode I w j row ω κ).2.1 : ℝ) (Links.center I w (j + 1) row ω)

theorem measurable_localReducedCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (κ : Closure.Output.RelCode) : Measurable fun ω => localReducedCost I w j row ω κ := by
  have he := measurable_maskedEnvironment I w (Closure.Improvement.linkBox I w j row)
  have hL := Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w j)
  have hR := Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w (j + 1))
  have ha : Measurable fun ω => (((Closure.Output.absCode I w j row ω κ).1 : ℤ) : ℝ) :=
    (measurable_of_countable (fun n : ℤ => ((n + κ.1 : ℤ) : ℝ))).comp
      (measurable_leftBase I w j row)
  have hb : Measurable fun ω => (((Closure.Output.absCode I w j row ω κ).2.1 : ℤ) : ℝ) :=
    (measurable_of_countable (fun n : ℤ => ((n + κ.2.1 : ℤ) : ℝ))).comp
      (measurable_rightBase I w j row)
  have h1 := Recipes.Primary.measurable_rawOccurrenceCost I.f.h he hL
    (Recipes.Integrator.LinkCoding.measurable_center I w j row) ha
  have h3 := Recipes.Primary.measurable_rawOccurrenceCost I.f.h he hR hb
    (Recipes.Integrator.LinkCoding.measurable_center I w (j + 1) row)
  have hlist : Measurable fun ω => Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment
      I w (Closure.Improvement.linkBox I w j row) ω) (Closure.Output.absCode I w j row ω κ).2.2 :=
    Recipes.Primary.measurable_select (measurable_baseVertex I w j row)
      (F := fun v ω => Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment I w
        (Closure.Improvement.linkBox I w j row) ω) (κ.2.2.map (· + v)))
      (fun v => Recipes.Primary.measurable_listCost he _)
  have hd : Measurable fun ω => I.f.h (walkPoint (Links.wall I w (j + 1) ω)
      ((Closure.Output.absCode I w j row ω κ).2.1 : ℝ) - walkPoint (Links.wall I w j ω)
        ((Closure.Output.absCode I w j row ω κ).1 : ℝ)) := by
    simp only [map_sub]
    exact (Recipes.Primary.measurable_form_walkPoint I.f.h hR hb).sub
      (Recipes.Primary.measurable_form_walkPoint I.f.h hL ha)
  exact (h1.add (hlist.sub hd)).add h3

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The two local center gauges of a link class (read on its box), common to all of its codes. -/
def localCenterGauges (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  Closure.Improvement.localInterpolatedGauge hPF hp hMoment hμ I w j
      (Closure.Improvement.linkBox I w j row) ω (Links.center I w j row ω) -
    Closure.Improvement.localInterpolatedGauge hPF hp hMoment hμ I w (j + 1)
      (Closure.Improvement.linkBox I w j row) ω (Links.center I w (j + 1) row ω)

theorem localVertexCost_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (κ : Closure.Output.RelCode) (h : Closure.Output.VertexEligible I w j row ω κ) :
    Closure.Output.localVertexCost hPF hp hMoment hμ I w j row ω κ =
      localReducedCost I w j row ω κ + localCenterGauges hPF hp hMoment hμ I w j row ω := by
  unfold Closure.Output.localVertexCost
  rw [dite_eq_left h]
  obtain ⟨hq, ha, hb, hseg⟩ := h.choose_spec.choose_spec
  unfold Closure.Improvement.localCost localReducedCost localCenterGauges
  rw [walkCost_of_segments _ _ h.choose hseg, Recipes.Primary.walkCost_eq_listCost, ha, hb]
  have hl : Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment I w
      (Closure.Improvement.linkBox I w j row) ω) h.choose.support =
      Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment I w
        (Closure.Improvement.linkBox I w j row) ω) (Closure.Output.absCode I w j row ω κ).2.2 := by
    rw [hq]
  rw [hl]
  ring

/-- **Each value of the localized selected relative code is a measurable event.** -/
theorem localSelectedCode_measurableSet (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (κ : Option Closure.Output.RelCode) :
    MeasurableSet {ω | Closure.Output.localSelectedCode hPF hp hMoment hμ I w j row ω = κ} :=
  measurableSet_firstMinimum_eq (fun ω κ' => localReducedCost I w j row ω κ')
    (localCenterGauges hPF hp hMoment hμ I w j row) (measurableSet_vertexEligible I w j row)
    (measurable_localReducedCost I w j row)
    (fun ω κ' h => localVertexCost_eq hPF hp hMoment hμ I w j row ω κ' h) κ

end Gauged

end Crossings

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
