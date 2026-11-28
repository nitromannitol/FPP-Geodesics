/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Routes
public import AhlbergHoffman.Strict.MI.MetricGraph.Endpoints
import Mathlib.Tactic

/-! # Reduction of fractional routes with fixed endpoints

Nonnegative
physical costs permit deletion of loops. Consecutive steps on the same
lattice edge can be combined without increasing cost. The retained
ordered point list is a sublist of the original one.
-/

@[expose] public noncomputable section

open Set
open scoped Classical NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

def routeLength : {x y : MetricGraphPoint} → MetricGraphWalk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => routeLength p + 1

theorem support_length {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    (MetricGraph.support p).length = routeLength p + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [MetricGraph.support, List.length_cons, routeLength, ih]

theorem support_append_right {x y z : MetricGraphPoint}
    (p : MetricGraphWalk x y) (q : MetricGraphWalk y z) :
    (MetricGraph.support q).Sublist (MetricGraph.support (MetricGraph.append p q)) := by
  induction p with
  | nil => exact List.Sublist.refl _
  | cons s p ih => exact (ih q).cons _

/-- Loop deletion retains an ordered sublist and does not increase cost. -/
theorem exists_nodup_route (env : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    ∃ q : MetricGraphWalk x y, (MetricGraph.support q).Sublist (MetricGraph.support p) ∧
      (MetricGraph.support q).Nodup ∧ metricGraphWalkCost env q ≤ metricGraphWalkCost env p := by
  induction p with
  | nil => exact ⟨.nil _, List.Sublist.refl _, List.nodup_singleton _, le_rfl⟩
  | @cons x z y s p ih =>
    obtain ⟨q, hsub, hnd, hc⟩ := ih
    by_cases hx : x ∈ MetricGraph.support q
    · obtain ⟨pre, post, hsplit⟩ := MetricGraph.exists_split q hx
      have hp := support_append_right pre post
      rw [← hsplit] at hp
      refine ⟨post, (hp.trans hsub).cons _, hp.nodup hnd, ?_⟩
      have hpost : metricGraphWalkCost env post ≤ metricGraphWalkCost env q := by
        rw [hsplit, MetricGraph.walkCost_append]
        exact le_add_self
      exact (hpost.trans hc).trans le_add_self
    · refine ⟨.cons s q, hsub.cons_cons _, List.nodup_cons.mpr ⟨hx, hnd⟩, ?_⟩
      change metricGraphStepCost env s + metricGraphWalkCost env q ≤
        metricGraphStepCost env s + metricGraphWalkCost env p
      exact add_le_add le_rfl hc

def swapStepEdge {x y : MetricGraphPoint} (s : MetricGraphStep x y) : MetricGraphStep x y where
  startVertex := s.endVertex
  endVertex := s.startVertex
  adjacent := s.adjacent.symm
  startFraction := ⟨1 - (s.startFraction : ℝ), sub_nonneg.mpr s.startFraction.property.2,
    by linarith only [s.startFraction.property.1]⟩
  endFraction := ⟨1 - (s.endFraction : ℝ), sub_nonneg.mpr s.endFraction.property.2,
    by linarith only [s.endFraction.property.1]⟩
  start_eq := by rw [s.start_eq]; module
  end_eq := by rw [s.end_eq]; module

theorem stepCost_swapStepEdge (env : Config) {x y : MetricGraphPoint} (s : MetricGraphStep x y) :
    metricGraphStepCost env (swapStepEdge s) = metricGraphStepCost env s := by
  apply NNReal.eq
  simp only [metricGraphStepCost, swapStepEdge, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
  have he : (⟨s(s.endVertex, s.startVertex), s.adjacent.symm⟩ : Edge) =
      ⟨s(s.startVertex, s.endVertex), s.adjacent⟩ := Subtype.ext Sym2.eq_swap
  rw [he]
  congr 1
  rw [show (1 - (s.endFraction : ℝ)) - (1 - (s.startFraction : ℝ)) =
    -((s.endFraction : ℝ) - (s.startFraction : ℝ)) by ring, abs_neg]

theorem exists_merge_steps_of_oriented_eq (env : Config) {x y z : MetricGraphPoint}
    (s : MetricGraphStep x y) (t : MetricGraphStep y z)
    (hu : s.startVertex = t.startVertex) (hv : s.endVertex = t.endVertex) :
    ∃ r : MetricGraphStep x z,
      metricGraphStepCost env r ≤ metricGraphStepCost env s + metricGraphStepCost env t := by
  have hfrac : s.endFraction = t.startFraction := by
    apply Subtype.ext
    apply AffineMap.lineMap_injective ℝ (fun h => s.adjacent.ne (MetricGraph.toPlane_injective h))
    simpa only [AffineMap.lineMap_apply_module, ← hu, ← hv] using s.end_eq.symm.trans t.start_eq
  let r : MetricGraphStep x z :=
    ⟨s.startVertex, s.endVertex, s.adjacent, s.startFraction, t.endFraction, s.start_eq,
      by simpa only [hu, hv] using t.end_eq⟩
  refine ⟨r, ?_⟩
  apply NNReal.coe_le_coe.mp
  simp only [metricGraphStepCost, r, NNReal.coe_add, NNReal.coe_mul, coe_nnnorm,
    Real.norm_eq_abs, ← hu, ← hv, ← hfrac]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
  have h := norm_add_le ((t.endFraction : ℝ) - (s.endFraction : ℝ))
    ((s.endFraction : ℝ) - (s.startFraction : ℝ))
  rw [sub_add_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans_eq (add_comm _ _)

theorem exists_merge_steps (env : Config) {x y z : MetricGraphPoint}
    (s : MetricGraphStep x y) (t : MetricGraphStep y z)
    (he : s(s.startVertex, s.endVertex) = s(t.startVertex, t.endVertex)) :
    ∃ r : MetricGraphStep x z,
      metricGraphStepCost env r ≤ metricGraphStepCost env s + metricGraphStepCost env t := by
  rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact exists_merge_steps_of_oriented_eq env s t hu hv
  · obtain ⟨r, hr⟩ := exists_merge_steps_of_oriented_eq env s (swapStepEdge t) hu hv
    exact ⟨r, by simpa only [stepCost_swapStepEdge] using hr⟩

/-- Choose a shortest description among the cheaper ordered subroutes.
The minimization here is over natural-number lengths, not physical costs. -/
theorem exists_minimal_subroute (env : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    ∃ q : MetricGraphWalk x y, (MetricGraph.support q).Sublist (MetricGraph.support p) ∧
      (MetricGraph.support q).Nodup ∧ metricGraphWalkCost env q ≤ metricGraphWalkCost env p ∧
      ∀ r : MetricGraphWalk x y, (MetricGraph.support r).Sublist (MetricGraph.support q) →
        metricGraphWalkCost env r ≤ metricGraphWalkCost env q → routeLength q ≤ routeLength r := by
  obtain ⟨q₀, hs₀, hn₀, hc₀⟩ := exists_nodup_route env p
  have hex : ∃ n : ℕ, ∃ q : MetricGraphWalk x y,
      (MetricGraph.support q).Sublist (MetricGraph.support p) ∧ (MetricGraph.support q).Nodup ∧
      metricGraphWalkCost env q ≤ metricGraphWalkCost env p ∧ routeLength q = n :=
    ⟨routeLength q₀, q₀, hs₀, hn₀, hc₀, rfl⟩
  obtain ⟨q, hs, hn, hc, hl⟩ := Nat.find_spec hex
  refine ⟨q, hs, hn, hc, fun r hr hcost => ?_⟩
  rw [hl]
  exact Nat.find_min' hex ⟨r, hr.trans hs, hr.nodup hn, hcost.trans hc, rfl⟩

/-- Every internal junction of a minimal subroute is a lattice vertex.
An interior point of an edge could otherwise be removed by combining its
two incident steps. -/
theorem vertices_of_minimal_subroute (env : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hmin : ∀ r : MetricGraphWalk x y, (MetricGraph.support r).Sublist (MetricGraph.support p) →
      metricGraphWalkCost env r ≤ metricGraphWalkCost env p → routeLength p ≤ routeLength r) :
    ∀ a ∈ MetricGraph.support p, a = x ∨ a = y ∨ ∃ z : ℤ × ℤ, a.val = toPlane z := by
  induction p with
  | nil =>
    intro a ha
    exact Or.inl (List.mem_singleton.mp ha)
  | @cons x z y s tail ih =>
    have htmin : ∀ r : MetricGraphWalk z y, (MetricGraph.support r).Sublist (MetricGraph.support tail) →
        metricGraphWalkCost env r ≤ metricGraphWalkCost env tail → routeLength tail ≤ routeLength r := by
      intro r hr hc
      have hm := hmin (.cons s r) (hr.cons_cons _) (add_le_add le_rfl hc)
      simpa only [routeLength, Nat.add_le_add_iff_right] using hm
    have ht := ih htmin
    cases tail with
    | nil =>
      intro a ha
      simp only [MetricGraph.support, List.mem_cons, List.not_mem_nil, or_false] at ha
      exact ha.imp id Or.inl
    | @cons z v y t rest =>
      have hne : s(s.startVertex, s.endVertex) ≠ s(t.startVertex, t.endVertex) := by
        intro he
        obtain ⟨r, hr⟩ := exists_merge_steps env s t he
        have hsub : (MetricGraph.support (.cons r rest)).Sublist
            (MetricGraph.support (.cons s (.cons t rest))) :=
          (List.Sublist.refl (MetricGraph.support rest)).cons z |>.cons_cons x
        have hcost : metricGraphWalkCost env (.cons r rest) ≤
            metricGraphWalkCost env (.cons s (.cons t rest)) := by
          change metricGraphStepCost env r + metricGraphWalkCost env rest ≤
            metricGraphStepCost env s + (metricGraphStepCost env t + metricGraphWalkCost env rest)
          exact (add_le_add hr le_rfl).trans_eq (add_assoc _ _ _)
        have hm := hmin (.cons r rest) hsub hcost
        simp only [routeLength] at hm
        omega
      have hz : ∃ u : ℤ × ℤ, z.val = toPlane u := by
        by_cases h0 : z.val = toPlane s.startVertex
        · exact ⟨s.startVertex, h0⟩
        by_cases h1 : z.val = toPlane s.endVertex
        · exact ⟨s.endVertex, h1⟩
        have hs : z.val ∈ segment ℝ (toPlane s.startVertex) (toPlane s.endVertex) := by
          rw [s.end_eq]
          simpa only [AffineMap.lineMap_apply_module] using lineMap_mem_segment ℝ
            (toPlane s.startVertex) (toPlane s.endVertex) s.endFraction.property
        have ht' : z.val ∈ segment ℝ (toPlane t.startVertex) (toPlane t.endVertex) := by
          rw [t.start_eq]
          simpa only [AffineMap.lineMap_apply_module] using lineMap_mem_segment ℝ
            (toPlane t.startVertex) (toPlane t.endVertex) t.startFraction.property
        exact False.elim (hne (MetricGraph.edge_eq_of_interior s.adjacent t.adjacent hs ht' h0 h1))
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact Or.inl h
      · rcases ht a h with rfl | h | h
        · exact Or.inr (Or.inr hz)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- Full route reduction with both physical endpoints fixed. -/
theorem exists_reduced_route (env : Config) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    ∃ q : MetricGraphWalk x y, (MetricGraph.support q).Sublist (MetricGraph.support p) ∧
      (MetricGraph.support q).Nodup ∧ metricGraphWalkCost env q ≤ metricGraphWalkCost env p ∧
      ∀ a ∈ MetricGraph.support q, a = x ∨ a = y ∨ ∃ z : ℤ × ℤ, a.val = toPlane z := by
  obtain ⟨q, hs, hn, hc, hm⟩ := exists_minimal_subroute env p
  exact ⟨q, hs, hn, hc, vertices_of_minimal_subroute env q hm⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
