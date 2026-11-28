/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedCode
public import AhlbergHoffman.Strict.Roads.Tracking
public import AhlbergHoffman.Strict.MI.MetricGraph.Endpoints
import Mathlib.Tactic

/-! # Vertex-ended reduction of a fractional route at a road

Deterministic statements about metric-graph walks whose internal points are lattice vertices:
* `stepCost_eq_norm`: a step costs its length times its edge weight;
* `trim_start`, `trim_end`: if a walk starts (ends) at a fractional occurrence of a road and its
  next (previous) point is a lattice vertex, that vertex is an end of the road's edge and the
  walk without its first (last) step, attached at that vertex occurrence, has no larger
  "signed" cost (the road's interpolated weight primitive at the attachment plus the walk cost);
* `exists_latticeWalk`: a walk all of whose support points are distinct lattice vertices is a
  lattice walk with the same segments and cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

/-! ### Road weight primitives -/

/-- The interpolated weight primitive of a road at an occurrence coordinate. -/
def roadCost (env : Config) (W : ParametrizedWalk) (u : ℝ) : ℝ :=
  Roads.interpolateSequence (Roads.costPrimitive env W) u

/-- The weight of the road's edge from occurrence `k`. -/
def edgeW (env : Config) (W : ParametrizedWalk) (k : ℤ) : ℝ :=
  (env ⟨s(W.1.1 k, W.1.1 (k + 1)), W.2.1 k⟩ : ℝ)

theorem edgeW_nonneg (env : Config) (W : ParametrizedWalk) (k : ℤ) : 0 ≤ edgeW env W k :=
  NNReal.coe_nonneg _

theorem costPrimitive_succ (env : Config) (W : ParametrizedWalk) (k : ℤ) :
    Roads.costPrimitive env W (k + 1) = Roads.costPrimitive env W k + edgeW env W k :=
  Roads.integerPrimitive_add_one _ k

theorem roadCost_eq (env : Config) (W : ParametrizedWalk) (a : ℝ) :
    roadCost env W a =
      Roads.costPrimitive env W ⌊a⌋ + (a - (⌊a⌋ : ℤ)) * edgeW env W ⌊a⌋ := by
  unfold roadCost Roads.interpolateSequence
  rw [costPrimitive_succ]
  ring

theorem roadCost_int (env : Config) (W : ParametrizedWalk) (k : ℤ) :
    roadCost env W (k : ℝ) = Roads.costPrimitive env W k := by
  rw [roadCost_eq, Int.floor_intCast, sub_self, zero_mul, add_zero]

theorem roadCost_int_succ (env : Config) (W : ParametrizedWalk) (k : ℤ) :
    roadCost env W ((k + 1 : ℤ) : ℝ) = Roads.costPrimitive env W k + edgeW env W k := by
  rw [roadCost_int, costPrimitive_succ]

/-! ### Steps and points of a road edge -/

theorem stepCost_eq_norm (env : Config) {x y : MetricGraphPoint} (s : MetricGraphStep x y) :
    (metricGraphStepCost env s : ℝ) =
      ‖y.val - x.val‖ * (env ⟨s(s.startVertex, s.endVertex), s.adjacent⟩ : ℝ) := by
  have h1 : y.val - x.val = ((s.endFraction : ℝ) - s.startFraction) •
      (toPlane s.endVertex - toPlane s.startVertex) := by
    rw [s.start_eq, s.end_eq]
    module
  rw [h1, norm_smul, Roads.norm_toPlane_sub_of_adj s.adjacent, mul_one, Real.norm_eq_abs]
  simp only [metricGraphStepCost, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]

theorem start_mem_stepSegment {x y : MetricGraphPoint} (s : MetricGraphStep x y) :
    x.val ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) := by
  rw [s.start_eq]
  exact ⟨1 - (s.startFraction : ℝ), s.startFraction, by linarith [s.startFraction.2.2],
    s.startFraction.2.1, by ring, rfl⟩

theorem end_mem_stepSegment {x y : MetricGraphPoint} (s : MetricGraphStep x y) :
    y.val ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) := by
  rw [s.end_eq]
  exact ⟨1 - (s.endFraction : ℝ), s.endFraction, by linarith [s.endFraction.2.2],
    s.endFraction.2.1, by ring, rfl⟩

theorem walkPoint_eq_frac (W : ParametrizedWalk) (a : ℝ) :
    walkPoint W a = (1 - (a - (⌊a⌋ : ℤ))) • toPlane (W.1.1 ⌊a⌋) +
      (a - (⌊a⌋ : ℤ)) • toPlane (W.1.1 (⌊a⌋ + 1)) := rfl

/-- A fractional occurrence is an interior point of the road's edge. -/
structure FracPoint (W : ParametrizedWalk) (a : ℝ) : Prop where
  pos : 0 < a - (⌊a⌋ : ℤ)
  lt : a - (⌊a⌋ : ℤ) < 1
  mem : walkPoint W a ∈ segment ℝ (toPlane (W.1.1 ⌊a⌋)) (toPlane (W.1.1 (⌊a⌋ + 1)))
  ne0 : walkPoint W a ≠ toPlane (W.1.1 ⌊a⌋)
  ne1 : walkPoint W a ≠ toPlane (W.1.1 (⌊a⌋ + 1))
  not_vertex : ∀ v : ℤ × ℤ, walkPoint W a ≠ toPlane v

theorem fracPoint_of_ne (W : ParametrizedWalk) {a : ℝ} (ha : a ≠ (⌊a⌋ : ℝ)) :
    FracPoint W a := by
  have hf0 : 0 < a - (⌊a⌋ : ℤ) :=
    lt_of_le_of_ne (Roads.occurrenceFraction_nonneg a) (fun h => ha (by linarith))
  have hf1 : a - (⌊a⌋ : ℤ) < 1 := by linarith [Int.lt_floor_add_one a]
  have hadj := W.2.1 ⌊a⌋
  have hne : toPlane (W.1.1 (⌊a⌋ + 1)) - toPlane (W.1.1 ⌊a⌋) ≠ 0 := by
    rw [← norm_ne_zero_iff, Roads.norm_toPlane_sub_of_adj hadj]
    exact one_ne_zero
  have hmem := Roads.walkPoint_mem_segment W a
  have h0 : walkPoint W a ≠ toPlane (W.1.1 ⌊a⌋) := by
    intro h
    rw [walkPoint_eq_frac] at h
    have h' : (a - (⌊a⌋ : ℤ)) • (toPlane (W.1.1 (⌊a⌋ + 1)) - toPlane (W.1.1 ⌊a⌋)) = 0 := by
      rw [← sub_eq_zero.mpr h]
      module
    rcases smul_eq_zero.mp h' with h'' | h''
    · linarith
    · exact hne h''
  have h1 : walkPoint W a ≠ toPlane (W.1.1 (⌊a⌋ + 1)) := by
    intro h
    rw [walkPoint_eq_frac] at h
    have h' : (1 - (a - (⌊a⌋ : ℤ))) •
        (toPlane (W.1.1 (⌊a⌋ + 1)) - toPlane (W.1.1 ⌊a⌋)) = 0 := by
      have h2 : (1 - (a - (⌊a⌋ : ℤ))) •
          (toPlane (W.1.1 (⌊a⌋ + 1)) - toPlane (W.1.1 ⌊a⌋)) =
          -(((1 - (a - (⌊a⌋ : ℤ))) • toPlane (W.1.1 ⌊a⌋) +
            (a - (⌊a⌋ : ℤ)) • toPlane (W.1.1 (⌊a⌋ + 1))) - toPlane (W.1.1 (⌊a⌋ + 1))) := by
        module
      rw [h2, sub_eq_zero.mpr h, neg_zero]
    rcases smul_eq_zero.mp h' with h'' | h''
    · linarith
    · exact hne h''
  refine ⟨hf0, hf1, hmem, h0, h1, fun v hv => ?_⟩
  rcases (MetricGraph.vertex_mem_segment_iff hadj).mp (hv ▸ hmem) with rfl | rfl
  · exact h0 hv
  · exact h1 hv

/-- The step leaving (entering) an interior point of a road edge lies on that edge; its lattice
end is one of the edge's two vertices. -/
theorem vertex_of_step_from_frac {W : ParametrizedWalk} {a : ℝ} (hf : FracPoint W a)
    {x z : MetricGraphPoint} (hx : x.val = walkPoint W a) (s : MetricGraphStep x z) {v : ℤ × ℤ}
    (hv : z.val = toPlane v) :
    (v = W.1.1 ⌊a⌋ ∨ v = W.1.1 (⌊a⌋ + 1)) ∧
      s(s.startVertex, s.endVertex) = s(W.1.1 ⌊a⌋, W.1.1 (⌊a⌋ + 1)) := by
  have he := MetricGraph.edge_eq_of_interior (W.2.1 ⌊a⌋) s.adjacent hf.mem
    (hx ▸ start_mem_stepSegment s) hf.ne0 hf.ne1
  have hz := end_mem_stepSegment s
  rw [← MetricGraph.segment_eq_of_edge_eq he, hv] at hz
  exact ⟨(MetricGraph.vertex_mem_segment_iff (W.2.1 ⌊a⌋)).mp hz, he.symm⟩

theorem vertex_of_step_to_frac {W : ParametrizedWalk} {b : ℝ} (hf : FracPoint W b)
    {z y : MetricGraphPoint} (hy : y.val = walkPoint W b) (s : MetricGraphStep z y) {v : ℤ × ℤ}
    (hv : z.val = toPlane v) :
    (v = W.1.1 ⌊b⌋ ∨ v = W.1.1 (⌊b⌋ + 1)) ∧
      s(s.startVertex, s.endVertex) = s(W.1.1 ⌊b⌋, W.1.1 (⌊b⌋ + 1)) := by
  have he := MetricGraph.edge_eq_of_interior (W.2.1 ⌊b⌋) s.adjacent hf.mem
    (hy ▸ end_mem_stepSegment s) hf.ne0 hf.ne1
  have hz := start_mem_stepSegment s
  rw [← MetricGraph.segment_eq_of_edge_eq he, hv] at hz
  exact ⟨(MetricGraph.vertex_mem_segment_iff (W.2.1 ⌊b⌋)).mp hz, he.symm⟩

theorem norm_vertex_sub_walkPoint (W : ParametrizedWalk) (a : ℝ) :
    ‖toPlane (W.1.1 (⌊a⌋ + 1)) - walkPoint W a‖ = 1 - (a - (⌊a⌋ : ℤ)) ∧
      ‖toPlane (W.1.1 ⌊a⌋) - walkPoint W a‖ = a - (⌊a⌋ : ℤ) := by
  have hn := Roads.norm_toPlane_sub_of_adj (W.2.1 ⌊a⌋)
  have hf0 := Roads.occurrenceFraction_nonneg a
  have hf1 := Roads.occurrenceFraction_le_one a
  constructor
  · have he : toPlane (W.1.1 (⌊a⌋ + 1)) - walkPoint W a =
        (1 - (a - (⌊a⌋ : ℤ))) • (toPlane (W.1.1 (⌊a⌋ + 1)) - toPlane (W.1.1 ⌊a⌋)) := by
      rw [walkPoint_eq_frac]
      module
    rw [he, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  · have he : toPlane (W.1.1 ⌊a⌋) - walkPoint W a =
        (a - (⌊a⌋ : ℤ)) • (toPlane (W.1.1 ⌊a⌋) - toPlane (W.1.1 (⌊a⌋ + 1))) := by
      rw [walkPoint_eq_frac]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hf0, norm_sub_rev, hn, mul_one]

theorem env_edge_congr (env : Config) {u v a b : ℤ × ℤ} (h : grid.Adj u v) (h' : grid.Adj a b)
    (he : s(u, v) = s(a, b)) : (env ⟨s(u, v), h⟩ : ℝ) = (env ⟨s(a, b), h'⟩ : ℝ) := by
  congr 2
  exact Subtype.ext he

/-! ### Walk decompositions -/

theorem support_copyGraphWalk {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') :
    MetricGraph.support (Deterministic.Slots.copyGraphWalk p hx hy) = MetricGraph.support p := by
  cases hx
  cases hy
  rfl

theorem cost_copy {x y x' y' : MetricGraphPoint} (env : Config) (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') :
    metricGraphWalkCost env (Deterministic.Slots.copyGraphWalk p hx hy) =
      metricGraphWalkCost env p :=
  Deterministic.Slots.cost_copyGraphWalk env p hx hy

theorem support_append_last {x z y : MetricGraphPoint} (q : MetricGraphWalk x z)
    (s : MetricGraphStep z y) :
    MetricGraph.support (MetricGraph.append q (.cons s (.nil y))) =
      MetricGraph.support q ++ [y] := by
  induction q with
  | nil => rfl
  | cons s' q ih =>
    change _ :: MetricGraph.support (MetricGraph.append q (.cons s (.nil y))) = _
    rw [ih]
    rfl

theorem exists_append_last {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hp : 0 < (Links.segments p).length) :
    ∃ (z : MetricGraphPoint) (q : MetricGraphWalk x z) (s : MetricGraphStep z y),
      p = MetricGraph.append q (.cons s (.nil y)) := by
  induction p with
  | nil => simp [Links.segments] at hp
  | @cons x z y s rest ih =>
    cases rest with
    | nil => exact ⟨x, .nil x, s, rfl⟩
    | cons s' rest' =>
      obtain ⟨z', q, t, h⟩ := ih (by simp [Links.segments])
      exact ⟨z', .cons s q, t, by rw [h]; rfl⟩

/-! ### Trimming the ends -/

theorem walkPointGraph_eq_of_vertex (W : ParametrizedWalk) (k : ℤ) {z : MetricGraphPoint}
    (hz : z.val = toPlane (W.1.1 k)) : z = Roads.walkPointGraph W k :=
  Subtype.ext (hz.trans (Roads.walkPoint_int W k).symm)

/-- **Trimming the start.** -/
theorem trim_start (env : Config) (W : ParametrizedWalk) (a : ℝ) {x y : MetricGraphPoint}
    (hx : x = Roads.walkPointGraph W a) (p : MetricGraphWalk x y)
    (hnd : (MetricGraph.support p).Nodup)
    (hv : ∀ z ∈ MetricGraph.support p, z = x ∨ z = y ∨ ∃ v : ℤ × ℤ, z.val = toPlane v)
    (hy : (∃ v : ℤ × ℤ, y.val = toPlane v) ∨ ∀ u v : ℤ × ℤ, grid.Adj u v →
      x.val ∈ segment ℝ (toPlane u) (toPlane v) → y.val ∉ segment ℝ (toPlane u) (toPlane v)) :
    ∃ (a' : ℤ) (q : MetricGraphWalk (Roads.walkPointGraph W a') y),
      (MetricGraph.support q).Sublist (MetricGraph.support p) ∧
      (∀ z ∈ MetricGraph.support q, z = y ∨ ∃ v : ℤ × ℤ, z.val = toPlane v) ∧
      roadCost env W a' - roadCost env W a + (metricGraphWalkCost env q : ℝ) ≤
        (metricGraphWalkCost env p : ℝ) := by
  by_cases hint : a = (⌊a⌋ : ℝ)
  · have hx' : x = Roads.walkPointGraph W (⌊a⌋ : ℤ) := hx.trans (by rw [← hint])
    refine ⟨⌊a⌋, Deterministic.Slots.copyGraphWalk p hx' rfl, ?_, ?_, ?_⟩
    · rw [support_copyGraphWalk]
    · intro z hz
      rw [support_copyGraphWalk] at hz
      rcases hv z hz with h | h | h
      · exact Or.inr ⟨W.1.1 ⌊a⌋, by rw [h, hx', Roads.walkPointGraph_int]; rfl⟩
      · exact Or.inl h
      · exact Or.inr h
    · rw [cost_copy, ← hint, sub_self, zero_add]
  · have hf := fracPoint_of_ne W hint
    have hxw : x.val = walkPoint W a := by rw [hx]; rfl
    cases p with
    | nil =>
      exfalso
      rcases hy with ⟨v, hv'⟩ | hy
      · exact hf.not_vertex v (hxw ▸ hv')
      · exact hy _ _ (W.2.1 ⌊a⌋) (hxw ▸ hf.mem) (hxw ▸ hf.mem)
    | @cons x z y s rest =>
      have hzx : z ≠ x := by
        intro h
        have hnd' := (List.nodup_cons.mp hnd).1
        exact hnd' (h ▸ MetricGraph.start_mem_support rest)
      have hzv : ∃ v : ℤ × ℤ, z.val = toPlane v := by
        rcases hv z (List.mem_cons_of_mem _ (MetricGraph.start_mem_support rest)) with h | h | h
        · exact absurd h hzx
        · rcases hy with h' | h'
          · exact h ▸ h'
          · exact absurd (h ▸ end_mem_stepSegment s)
              (h' _ _ s.adjacent (start_mem_stepSegment s))
        · exact h
      obtain ⟨v, hzv⟩ := hzv
      obtain ⟨hv01, hedge⟩ := vertex_of_step_from_frac hf hxw s hzv
      have hcost : (metricGraphWalkCost env (.cons s rest) : ℝ) =
          ‖toPlane v - walkPoint W a‖ * edgeW env W ⌊a⌋ + metricGraphWalkCost env rest := by
        change ((metricGraphStepCost env s + metricGraphWalkCost env rest : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_add, stepCost_eq_norm, hzv, hxw, env_edge_congr env s.adjacent
          (W.2.1 ⌊a⌋) hedge]
        rfl
      have hsupp : ∀ w ∈ MetricGraph.support rest, w = y ∨ ∃ v : ℤ × ℤ, w.val = toPlane v := by
        intro w hw
        rcases hv w (List.mem_cons_of_mem _ hw) with h | h | h
        · exact absurd (h ▸ hw) (List.nodup_cons.mp hnd).1
        · exact Or.inl h
        · exact Or.inr h
      have hn := norm_vertex_sub_walkPoint W a
      have hw0 := edgeW_nonneg env W ⌊a⌋
      rcases hv01 with rfl | rfl
      · have hz' := walkPointGraph_eq_of_vertex W ⌊a⌋ hzv
        refine ⟨⌊a⌋, Deterministic.Slots.copyGraphWalk rest hz' rfl, ?_, ?_, ?_⟩
        · rw [support_copyGraphWalk]
          exact List.sublist_cons_self _ _
        · intro w hw
          rw [support_copyGraphWalk] at hw
          exact hsupp w hw
        · rw [cost_copy, hcost, hn.2, roadCost_int, roadCost_eq]
          nlinarith [hf.pos]
      · have hz' := walkPointGraph_eq_of_vertex W (⌊a⌋ + 1) hzv
        refine ⟨⌊a⌋ + 1, Deterministic.Slots.copyGraphWalk rest hz' rfl, ?_, ?_, ?_⟩
        · rw [support_copyGraphWalk]
          exact List.sublist_cons_self _ _
        · intro w hw
          rw [support_copyGraphWalk] at hw
          exact hsupp w hw
        · rw [cost_copy, hcost, hn.1, roadCost_int_succ, roadCost_eq]
          linarith

/-- **Trimming the end.** -/
theorem trim_end (env : Config) (W : ParametrizedWalk) (b : ℝ) {x y : MetricGraphPoint}
    (hy : y = Roads.walkPointGraph W b) (p : MetricGraphWalk x y)
    (hnd : (MetricGraph.support p).Nodup)
    (hv : ∀ z ∈ MetricGraph.support p, z = y ∨ ∃ v : ℤ × ℤ, z.val = toPlane v)
    (hx : ∃ v : ℤ × ℤ, x.val = toPlane v) :
    ∃ (b' : ℤ) (q : MetricGraphWalk x (Roads.walkPointGraph W b')),
      (MetricGraph.support q).Sublist (MetricGraph.support p) ∧
      (∀ z ∈ MetricGraph.support q, ∃ v : ℤ × ℤ, z.val = toPlane v) ∧
      roadCost env W b - roadCost env W b' + (metricGraphWalkCost env q : ℝ) ≤
        (metricGraphWalkCost env p : ℝ) := by
  by_cases hint : b = (⌊b⌋ : ℝ)
  · have hy' : y = Roads.walkPointGraph W (⌊b⌋ : ℤ) := hy.trans (by rw [← hint])
    refine ⟨⌊b⌋, Deterministic.Slots.copyGraphWalk p rfl hy', ?_, ?_, ?_⟩
    · rw [support_copyGraphWalk]
    · intro z hz
      rw [support_copyGraphWalk] at hz
      rcases hv z hz with h | h
      · exact ⟨W.1.1 ⌊b⌋, by rw [h, hy', Roads.walkPointGraph_int]; rfl⟩
      · exact h
    · rw [cost_copy, ← hint, sub_self, zero_add]
  · have hf := fracPoint_of_ne W hint
    have hyw : y.val = walkPoint W b := by rw [hy]; rfl
    have hlen : 0 < (Links.segments p).length := by
      cases p with
      | nil =>
        obtain ⟨v, hv'⟩ := hx
        exact absurd (hyw ▸ hv') (hf.not_vertex v)
      | cons s rest => simp [Links.segments]
    obtain ⟨z, q₀, s, rfl⟩ := exists_append_last p hlen
    rw [support_append_last] at hnd hv
    have hyq : y ∉ MetricGraph.support q₀ := by
      intro h
      exact (List.nodup_append.mp hnd).2.2 y h y (List.mem_singleton_self y) rfl
    have hzv : ∃ v : ℤ × ℤ, z.val = toPlane v := by
      rcases hv z (List.mem_append_left _ (MetricGraph.end_mem_support q₀)) with h | h
      · exact absurd (h ▸ MetricGraph.end_mem_support q₀) hyq
      · exact h
    obtain ⟨v, hzv⟩ := hzv
    obtain ⟨hv01, hedge⟩ := vertex_of_step_to_frac hf hyw s hzv
    have hcost : (metricGraphWalkCost env (MetricGraph.append q₀ (.cons s (.nil y))) : ℝ) =
        metricGraphWalkCost env q₀ + ‖walkPoint W b - toPlane v‖ * edgeW env W ⌊b⌋ := by
      rw [MetricGraph.walkCost_append, NNReal.coe_add]
      change _ + ((metricGraphStepCost env s + 0 : ℝ≥0) : ℝ) = _
      rw [add_zero, stepCost_eq_norm, hzv, hyw,
        env_edge_congr env s.adjacent (W.2.1 ⌊b⌋) hedge]
      rfl
    have hsupp : ∀ w ∈ MetricGraph.support q₀, ∃ v : ℤ × ℤ, w.val = toPlane v := by
      intro w hw
      rcases hv w (List.mem_append_left _ hw) with h | h
      · exact absurd (h ▸ hw) hyq
      · exact h
    have hn := norm_vertex_sub_walkPoint W b
    have hw0 := edgeW_nonneg env W ⌊b⌋
    rcases hv01 with rfl | rfl
    · have hz' := walkPointGraph_eq_of_vertex W ⌊b⌋ hzv
      refine ⟨⌊b⌋, Deterministic.Slots.copyGraphWalk q₀ rfl hz', ?_, ?_, ?_⟩
      · rw [support_copyGraphWalk, support_append_last]
        exact List.sublist_append_left _ _
      · intro w hw
        rw [support_copyGraphWalk] at hw
        exact hsupp w hw
      · rw [cost_copy, hcost, norm_sub_rev, hn.2, roadCost_int, roadCost_eq]
        linarith
    · have hz' := walkPointGraph_eq_of_vertex W (⌊b⌋ + 1) hzv
      refine ⟨⌊b⌋ + 1, Deterministic.Slots.copyGraphWalk q₀ rfl hz', ?_, ?_, ?_⟩
      · rw [support_copyGraphWalk, support_append_last]
        exact List.sublist_append_left _ _
      · intro w hw
        rw [support_copyGraphWalk] at hw
        exact hsupp w hw
      · rw [cost_copy, hcost, norm_sub_rev, hn.1, roadCost_int_succ, roadCost_eq]
        nlinarith [hf.lt]

/-! ### Lattice walks -/

/-- A walk whose support points are distinct lattice vertices is a lattice walk. -/
theorem exists_latticeWalk (env : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hnd : (MetricGraph.support p).Nodup)
    (hv : ∀ z ∈ MetricGraph.support p, ∃ v : ℤ × ℤ, z.val = toPlane v) :
    ∀ {u v : ℤ × ℤ}, x.val = toPlane u → y.val = toPlane v →
      ∃ q : grid.Walk u v, Links.segments p = Closure.Output.walkSegments q ∧
        (metricGraphWalkCost env p : ℝ) = (walkCost env q : ℝ) := by
  induction p with
  | nil x =>
    intro u v hu hv'
    have huv : u = v := MetricGraph.toPlane_injective (hu.symm.trans hv')
    subst huv
    exact ⟨.nil, rfl, rfl⟩
  | @cons x z y s rest ih =>
    intro u v hu hv'
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨u', hu'⟩ := hv z (List.mem_cons_of_mem _ (MetricGraph.start_mem_support rest))
    have hxz : x ≠ z := fun h => hnd'.1 (h ▸ MetricGraph.start_mem_support rest)
    have huu' : u ≠ u' := by
      intro h
      apply hxz
      apply Subtype.ext
      rw [hu, hu', h]
    have hs0 := (MetricGraph.vertex_mem_segment_iff s.adjacent).mp (hu ▸ start_mem_stepSegment s)
    have hs1 := (MetricGraph.vertex_mem_segment_iff s.adjacent).mp (hu' ▸ end_mem_stepSegment s)
    have hadj : grid.Adj u u' := by
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
      · exact absurd rfl huu'
      · exact s.adjacent
      · exact s.adjacent.symm
      · exact absurd rfl huu'
    obtain ⟨q, hseg, hcost⟩ := ih hnd'.2
      (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hu' hv'
    refine ⟨.cons hadj q, ?_, ?_⟩
    · change (x.val, z.val) :: Links.segments rest = (toPlane u, toPlane u') ::
        Closure.Output.walkSegments q
      rw [hu, hu', hseg]
    · change ((metricGraphStepCost env s + metricGraphWalkCost env rest : ℝ≥0) : ℝ) =
        ((env ⟨s(u, u'), hadj⟩ + walkCost env q : ℝ≥0) : ℝ)
      rw [NNReal.coe_add, NNReal.coe_add, hcost, stepCost_of_vertices env s hadj hu hu']

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
