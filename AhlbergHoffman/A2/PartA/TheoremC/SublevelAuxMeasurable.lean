/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BusemannAux
public import AhlbergHoffman.R418.Exist.Projection

/-!
# Borel sets of rays and of end orders

The set of pairs of an environment and a ray from the path itself, the order of ends of three measurable paths,
and the canonical endpoint at the starting point of a path are all Borel.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem measurableSet_endsCCW {α : Type*} [MeasurableSpace α] {f₁ f₂ f₃ : α → ℕ → Z2}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    MeasurableSet {a | EndsCCW (f₁ a) (f₂ a) (f₃ a)} := by
  have hk : ∀ (f : α → ℕ → Z2), Measurable f → ∀ k, Measurable fun a => f a k :=
    fun f hf k => (measurable_pi_apply k).comp hf
  have hvisit : ∀ (f : α → ℕ → Z2), Measurable f → ∀ n k, MeasurableSet {a | IsLastVisit (f a) n k} := by
    intro f hf n k
    unfold IsLastVisit
    rw [measurableSet_setOfPred]
    refine Measurable.and ?_ (Measurable.forall fun j => ?_)
    · exact (Measurable.of_discrete (f := fun x : Z2 => max |x.1| |x.2| ≤ (n : ℤ))).comp (hk f hf k)
    · exact Measurable.imp (measurable_const) ((Measurable.of_discrete (f := fun x : Z2 => (n : ℤ) < max |x.1| |x.2|)).comp (hk f hf j))
  unfold EndsCCW
  simp only [eventually_atTop]
  rw [measurableSet_setOfPred]
  refine Measurable.exists fun N => Measurable.forall fun n => Measurable.imp measurable_const ?_
  refine Measurable.exists fun k₁ => Measurable.exists fun k₂ => Measurable.exists fun k₃ => ?_
  refine ((measurableSet_setOfPred.1 (hvisit f₁ h₁ n k₁)).and
    ((measurableSet_setOfPred.1 (hvisit f₂ h₂ n k₂)).and
      ((measurableSet_setOfPred.1 (hvisit f₃ h₃ n k₃)).and ?_)))
  have hm : Measurable fun a => (f₁ a k₁, f₂ a k₂, f₃ a k₃) :=
    (hk f₁ h₁ k₁).prodMk ((hk f₂ h₂ k₂).prodMk (hk f₃ h₃ k₃))
  exact (Measurable.of_discrete (f := fun x : Z2 × Z2 × Z2 =>
    ArgCCW ⟨((x.1).1 : ℝ), ((x.1).2 : ℝ)⟩ ⟨((x.2.1).1 : ℝ), ((x.2.1).2 : ℝ)⟩
      ⟨((x.2.2).1 : ℝ), ((x.2.2).2 : ℝ)⟩)).comp hm

theorem measurableSet_isRay :
    MeasurableSet {p : Config × (ℕ → Z2) | p.2 ∈ rays p.1 (p.2 0)} := by
  have hc : ∀ i : ℕ, Measurable fun p : Config × (ℕ → Z2) => p.2 i :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have hpair (i j : ℕ) : Measurable fun p : Config × (ℕ → Z2) => (p.1, (p.2 i, p.2 j)) :=
    measurable_fst.prodMk ((hc i).prodMk (hc j))
  have hT (i j : ℕ) : Measurable fun p : Config × (ℕ → Z2) =>
      (passageTime p.1 (p.2 i) (p.2 j) : ℝ) := by
    have h : Measurable fun p : Config × (Z2 × Z2) =>
        (passageTime p.1 p.2.1 p.2.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real v.1 v.2
    exact h.comp (hpair i j)
  have hwt (i j : ℕ) : Measurable fun p : Config × (ℕ → Z2) =>
      R418.Exist.wt p.1 (p.2 i) (p.2 j) := by
    have h : Measurable fun p : Config × (Z2 × Z2) =>
        R418.Exist.wt p.1 p.2.1 p.2.2 := by
      refine measurable_from_prod_countable_left fun v => ?_
      by_cases hv : grid.Adj v.1 v.2
      · simp only [R418.Exist.wt, hv, dite_true]
        exact (measurable_pi_apply (⟨s(v.1, v.2), hv⟩ : Edge)).coe_nnreal_real
      · simp only [R418.Exist.wt, hv, dite_false]
        exact measurable_const
    exact h.comp (hpair i j)
  simp_rw [rays, mem_ofPred_eq, true_and, R418.Exist.isRay_iff, ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun (k : ℕ) => ?_
    exact ((hc k).prodMk (hc (k + 1)))
      (MeasurableSet.of_discrete (s := {p : Z2 × Z2 | grid.Adj p.1 p.2}))
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (hT i (i + n))
        (Finset.measurable_sum (Finset.range n) fun k _ => hwt (i + k) (i + k + 1))

theorem measurable_family_eval {G : Config → Z2 → ℕ → Z2} (hG : Measurable G) :
    Measurable fun p : Config × (ℕ → Z2) => G p.1 (p.2 0) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h : Measurable fun q : Config × Z2 => G q.1 q.2 k :=
    measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply k).comp ((measurable_pi_apply y).comp hG)
  exact h.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))

end AhlbergHoffman.A2.PartA
