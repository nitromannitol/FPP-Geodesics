/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Events
public import AhlbergHoffman.A2.PartC.Barrier.Prefixes
public import AhlbergHoffman.A2.PartC.Barrier.Probability
public import AhlbergHoffman.A2.PartC.Obligations.Wedge

/-! # Measurable uniform prefix tests for the four minor wedges -/

@[expose] public section

open MeasureTheory Filter Set SimpleGraph
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

def expectationEnd_prefixEvent (G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R : Fin 6 → Config → ℕ → ℤ × ℤ) (m K : ℕ) : Set Config :=
  {ω | ∀ y : ℤ × ℤ, (K : ℤ) ≤ max |y.1| |y.2| → ∀ α : Fin 5, α ≠ 2 →
    ω ∈ Barrier.wedgeByWalkEvent (R α.castSucc) (R α.succ) y →
      ∀ q : grid.Walk 0 y, IsGeodesic ω q →
        ∃ s : Fin 6, ∀ j ≤ m, q.getVert j = G s ω 0 j}

theorem expectationEnd_measurableSet_prefixEvent
    (G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R : Fin 6 → Config → ℕ → ℤ × ℤ)
    (hG : ∀ s, Measurable (G s)) (hR : ∀ s n, Measurable fun ω => R s ω n)
    (m K : ℕ) : MeasurableSet (expectationEnd_prefixEvent G R m K) := by
  have heq : expectationEnd_prefixEvent G R m K =
      ⋂ y : ℤ × ℤ, ⋂ (_ : (K : ℤ) ≤ max |y.1| |y.2|),
      ⋂ α : Fin 5, ⋂ (_ : α ≠ 2),
      (Barrier.wedgeByWalkEvent (R α.castSucc) (R α.succ) y)ᶜ ∪
        ⋂ q : grid.Walk 0 y, {ω | ¬ IsGeodesic ω q} ∪
          ⋃ s : Fin 6, ⋂ j : ℕ, ⋂ (_ : j ≤ m), {ω | q.getVert j = G s ω 0 j} := by
    ext ω
    simp only [expectationEnd_prefixEvent, mem_ofPred_eq, mem_iInter, mem_union,
      mem_compl_iff, mem_iUnion]
    simp only [← imp_iff_not_or]
  rw [heq]
  apply MeasurableSet.iInter
  intro y
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro α
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.union
  · exact (Barrier.measurableSet_wedgeByWalkEvent _ _ (hR _) (hR _) y).compl
  · apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.union
    · exact (measurableSet_eq_fun (Shape.measurable_walkCost q)
        (Shape.measurable_passageTime 0 y)).compl
    · apply MeasurableSet.iUnion
      intro s
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_eq_fun measurable_const
        ((measurable_pi_apply j).comp ((measurable_pi_apply 0).comp (hG s)))

theorem expectationEnd_prefix_of_common_prefix {ω : Config} (hω : IsMetricConfig ω)
    {a b E C : ℕ → ℤ × ℤ} (ha : a ∈ rays ω 0) (hb : b ∈ rays ω 0)
    (hE : E ∈ rays ω 0) (hext : EndsCCW b E a) {m : ℕ} (hm : 1 ≤ m)
    (haC : AgreeUpTo a C m) (hbC : AgreeUpTo b C m) (hEC : ¬ AgreeUpTo E C m)
    {y : ℤ × ℤ} (hy : y ∈ wedge a b E hω ha hb hE (Or.inr hext))
    (hfar : (m : ℤ) ≤ max |y.1| |y.2|) (q : grid.Walk 0 y)
    (hq : IsGeodesic ω q) : ∀ j ≤ m, q.getVert j = C j := by
  have hstem : AgreeUpTo a b m := fun j hj => (haC j hj).trans (hbC j hj).symm
  have hEa : ¬ AgreeUpTo E a m := fun h => hEC fun j hj => (h j hj).trans (haC j hj)
  have hp := geodesic_prefix_of_mem_wedge hω ha hb hE (Or.inr hext) hm hstem hEa hy
    (by simpa only [sub_zero] using hfar) q hq
  exact fun j hj => (hp.2 j hj).trans (haC j hj)

theorem expectationEnd_eventually_prefixEvent
    {ω : Config} (hω : IsMetricConfig ω)
    (G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R : Fin 6 → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
    (hR : ∀ s, R s ω ∈ rays ω 0) (hE : E ω ∈ rays ω 0)
    (hord : ∀ i j : Fin 6, i < j → EndsCCW (R j ω) (E ω) (R i ω))
    {m : ℕ} (hm : 1 ≤ m)
    (hcases : ∀ α : Fin 5, α ≠ 2 →
      (∃ s : Fin 6, AgreeUpTo (R α.castSucc ω) (G s ω 0) m ∧
        AgreeUpTo (R α.succ ω) (G s ω 0) m ∧ ¬ AgreeUpTo (E ω) (G s ω 0) m) ∨
      ∃ s t : Fin 6, R α.castSucc ω = G s ω 0 ∧ R α.succ ω = G t ω 0 ∧
        ∀ g ∈ rays ω 0, ¬ EndsCCW (R α.castSucc ω) g (R α.succ ω)) :
    ∀ᶠ K in atTop, ω ∈ expectationEnd_prefixEvent G R m K := by
  have hα (α : Fin 5) : ∃ K : ℕ, ∀ y : ℤ × ℤ,
      (K : ℤ) ≤ max |y.1| |y.2| → α ≠ 2 →
      ω ∈ Barrier.wedgeByWalkEvent (R α.castSucc) (R α.succ) y →
      ∀ q : grid.Walk 0 y, IsGeodesic ω q →
        ∃ s : Fin 6, ∀ j ≤ m, q.getVert j = G s ω 0 j := by
    by_cases hmain : α = 2
    · exact ⟨0, fun _ _ h => (h hmain).elim⟩
    have hext := hord α.castSucc α.succ α.castSucc_lt_succ
    rcases hcases α hmain with ⟨s, ha, hb, hsep⟩ | ⟨s, t, hs, ht, hempty⟩
    · refine ⟨m, fun y hy _ hw q hq => ⟨s, ?_⟩⟩
      exact expectationEnd_prefix_of_common_prefix hω (hR _) (hR _) hE hext hm ha hb hsep
        ((Barrier.mem_wedgeByWalkEvent_iff hω (hR _) (hR _) hE hext y).mp hw) hy q hq
    · obtain ⟨K, hK⟩ := exists_geodesic_prefix_of_empty hω (hR _) (hR _) hE hext hempty hm
      refine ⟨K, fun y hy _ hw q hq => ?_⟩
      have hh := (hK y ((Barrier.mem_wedgeByWalkEvent_iff hω (hR _) (hR _) hE hext y).mp hw)
        (by simpa only [sub_zero] using hy) q hq).2
      rcases hh with hh | hh
      · exact ⟨s, fun j hj => (hh j hj).trans (congrFun hs j)⟩
      · exact ⟨t, fun j hj => (hh j hj).trans (congrFun ht j)⟩
  choose K hK using hα
  filter_upwards [eventually_ge_atTop (Finset.univ.sup K)] with N hN y hy α hminor hw q hq
  have hKN : K α ≤ N := (Finset.le_sup (Finset.mem_univ α)).trans hN
  have hKN' : (K α : ℤ) ≤ (N : ℤ) := by exact_mod_cast hKN
  exact hK α y (hKN'.trans hy) hminor hw q hq

end AhlbergHoffman.A2.PartC
