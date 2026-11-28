/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.MeasNodes
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Joint measurability of the node formula -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

variable {α : Type*} [MeasurableSpace α] {τ : α → ℕ → ℝ} {D : α → ℕ → Cocycle}
  {s : α → ℝ} {L : α → ℝ}

theorem measurable_nearNode (hτ : ∀ n, Measurable fun a => τ a n) (hs : Measurable s) (k : ℕ) :
    Measurable (fun a => nearNode (τ a) k (s a)) := by
  have hc (n : ℕ) : MeasurableSet {a | |τ a n - s a| < 1 / ((k : ℝ) + 1)} :=
    measurableSet_lt (continuous_abs.measurable.comp ((hτ n).sub hs)) measurable_const
  have hm : ∀ N, MeasurableSet {a | |τ a N - s a| < 1 / ((k : ℝ) + 1) ∨
      ∀ j, ¬ |τ a j - s a| < 1 / ((k : ℝ) + 1)} := by
    intro N
    have h2 : MeasurableSet {a | ∀ j, ¬ |τ a j - s a| < 1 / ((k : ℝ) + 1)} := by
      have : {a | ∀ j, ¬ |τ a j - s a| < 1 / ((k : ℝ) + 1)} =
          ⋂ j, (({a | |τ a j - s a| < 1 / ((k : ℝ) + 1)}) ᶜ) := by
        ext a
        simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
      rw [this]
      exact MeasurableSet.iInter fun j => (hc j).compl
    exact (hc N).union h2
  exact measurable_find (p := fun a N => |τ a N - s a| < 1 / ((k : ℝ) + 1) ∨
      ∀ j, ¬ |τ a j - s a| < 1 / ((k : ℝ) + 1)) _ hm

theorem measurable_nodeLimit (hτ : ∀ n, Measurable fun a => τ a n)
    (hD : ∀ n x y, Measurable fun a => D a n x y) (hs : Measurable s) (x y : Vertex) :
    Measurable (fun a => nodeLimit (τ a) (D a) (s a) x y) := by
  have hk (k : ℕ) : Measurable (fun a => D a (nearNode (τ a) k (s a)) x y) := by
    have h1 : Measurable (fun p : α × ℕ => D p.1 p.2 x y) :=
      measurable_from_prod_countable_left (fun n => hD n x y)
    exact h1.comp (measurable_id.prodMk (measurable_nearNode hτ hs k))
  exact (StronglyMeasurable.limUnder (l := atTop) (fun k => (hk k).stronglyMeasurable)).measurable

theorem measurable_memNodes (hτ : ∀ n, Measurable fun a => τ a n) (hs : Measurable s) :
    MeasurableSet {a | MemNodes (τ a) (s a)} := by
  have : {a | MemNodes (τ a) (s a)} =
      ⋂ k : ℕ, ⋃ n, {a | |τ a n - s a| < 1 / ((k : ℝ) + 1)} := by
    ext a
    simp only [MemNodes, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    measurableSet_lt (continuous_abs.measurable.comp ((hτ n).sub hs)) measurable_const

theorem measurable_nodeLeft (hτ : ∀ n, Measurable fun a => τ a n) (hs : Measurable s) :
    Measurable (fun a => nodeLeft (τ a) (s a)) := by
  refine Measurable.ite (measurable_memNodes hτ hs) hs (Measurable.iSup fun n => ?_)
  exact Measurable.ite (measurableSet_le (hτ n) hs) (hτ n) (hτ 0)

theorem measurable_nodeRight (hτ : ∀ n, Measurable fun a => τ a n) (hL : Measurable L)
    (hs : Measurable s) : Measurable (fun a => nodeRight (τ a) (L a) (s a)) := by
  refine Measurable.ite (measurable_memNodes hτ hs) hs (Measurable.iInf fun n => ?_)
  exact Measurable.ite (measurableSet_le hs (hτ n)) (hτ n) hL

/-- Every coordinate of the node formula is jointly measurable in the data and the time. -/
theorem measurable_nodeFill (hτ : ∀ n, Measurable fun a => τ a n)
    (hD : ∀ n x y, Measurable fun a => D a n x y) (hL : Measurable L) (x y : Vertex) :
    Measurable (fun p : α × ℝ => nodeFill (τ p.1) (D p.1) (L p.1) p.2 x y) := by
  have hτ' (n : ℕ) : Measurable fun p : α × ℝ => τ p.1 n := (hτ n).comp measurable_fst
  have hD' (n : ℕ) (x y : Vertex) : Measurable fun p : α × ℝ => D p.1 n x y :=
    (hD n x y).comp measurable_fst
  have hL' : Measurable fun p : α × ℝ => L p.1 := hL.comp measurable_fst
  have hr : Measurable fun p : α × ℝ => max 0 (min p.2 (L p.1)) :=
    measurable_const.max (measurable_snd.min hL')
  have hl := measurable_nodeLeft hτ' hr
  have hu := measurable_nodeRight hτ' hL' hr
  have hll := measurable_nodeLimit hτ' hD' hl x y
  have hul := measurable_nodeLimit hτ' hD' hu x y
  have hleq : MeasurableSet {p : α × ℝ | nodeLeft (τ p.1) (max 0 (min p.2 (L p.1))) =
      nodeRight (τ p.1) (L p.1) (max 0 (min p.2 (L p.1)))} := measurableSet_eq_fun hl hu
  have haff : Measurable fun p : α × ℝ =>
      affineCocycle (nodeLeft (τ p.1) (max 0 (min p.2 (L p.1))))
        (nodeRight (τ p.1) (L p.1) (max 0 (min p.2 (L p.1))))
        (fun x y => nodeLimit (τ p.1) (D p.1) (nodeLeft (τ p.1) (max 0 (min p.2 (L p.1)))) x y)
        (fun x y => nodeLimit (τ p.1) (D p.1)
          (nodeRight (τ p.1) (L p.1) (max 0 (min p.2 (L p.1)))) x y)
        (max 0 (min p.2 (L p.1))) x y := by
    simp only [affineCocycle]
    exact (((hu.sub hl |> fun h => (hu.sub hr).div (hu.sub hl)).mul hll).add
      (((hr.sub hl).div (hu.sub hl)).mul hul))
  have key : Measurable (Set.piecewise
      {p : α × ℝ | nodeLeft (τ p.1) (max 0 (min p.2 (L p.1))) =
        nodeRight (τ p.1) (L p.1) (max 0 (min p.2 (L p.1)))}
      (fun p : α × ℝ => nodeLimit (τ p.1) (D p.1)
        (nodeLeft (τ p.1) (max 0 (min p.2 (L p.1)))) x y)
      (fun p : α × ℝ =>
      affineCocycle (nodeLeft (τ p.1) (max 0 (min p.2 (L p.1))))
        (nodeRight (τ p.1) (L p.1) (max 0 (min p.2 (L p.1))))
        (fun x y => nodeLimit (τ p.1) (D p.1) (nodeLeft (τ p.1) (max 0 (min p.2 (L p.1)))) x y)
        (fun x y => nodeLimit (τ p.1) (D p.1)
          (nodeRight (τ p.1) (L p.1) (max 0 (min p.2 (L p.1)))) x y)
        (max 0 (min p.2 (L p.1))) x y)) := Measurable.piecewise hleq hll haff
  convert key using 1
  funext p
  simp only [nodeFill, Set.piecewise, mem_ofPred_eq]
  split_ifs <;> rfl

end AhlbergHoffman.A2.PartB.CornerFlux
