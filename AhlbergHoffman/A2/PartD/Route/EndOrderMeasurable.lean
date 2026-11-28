/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# Borel measurability of the end relations

The cross-root end relations are Borel. All three relations are countable Boolean combinations of
conditions on finitely many coordinates of paths with values in the countable discrete space `ℤ × ℤ`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.A2.PartD

private theorem endOrderMeas_pred {α : Type*} [MeasurableSpace α] (P : ℤ × ℤ → Prop)
    (f : α → ℤ × ℤ) (hf : Measurable f) : MeasurableSet {a | P (f a)} :=
  hf (MeasurableSet.of_discrete (s := {z | P z}))

private theorem endOrderMeas_coord {α : Type*} [MeasurableSpace α] (f : α → ℕ → ℤ × ℤ)
    (hf : Measurable f) (k : ℕ) : Measurable fun a => f a k :=
  (measurable_pi_apply k).comp hf

private theorem endOrderMeas_lastVisit {α : Type*} [MeasurableSpace α] (f : α → ℕ → ℤ × ℤ)
    (hf : Measurable f) (n k : ℕ) : MeasurableSet {a | IsLastVisit (f a) n k} := by
  have h1 : MeasurableSet {a | max |(f a k).1| |(f a k).2| ≤ (n : ℤ)} :=
    endOrderMeas_pred (fun z => max |z.1| |z.2| ≤ (n : ℤ)) _ (endOrderMeas_coord f hf k)
  have h2 : MeasurableSet {a | ∀ j : ℕ, k < j → (n : ℤ) < max |(f a j).1| |(f a j).2|} := by
    have : {a | ∀ j : ℕ, k < j → (n : ℤ) < max |(f a j).1| |(f a j).2|} =
        ⋂ j : ℕ, ⋂ (_ : k < j), {a | (n : ℤ) < max |(f a j).1| |(f a j).2|} := by
      ext a; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      endOrderMeas_pred (fun z => (n : ℤ) < max |z.1| |z.2|) _ (endOrderMeas_coord f hf j)
  exact h1.inter h2

private theorem endOrderMeas_eventually {α : Type*} [MeasurableSpace α] (S : ℕ → Set α)
    (hS : ∀ n, MeasurableSet (S n)) : MeasurableSet {a | ∀ᶠ n : ℕ in atTop, a ∈ S n} := by
  have : {a | ∀ᶠ n : ℕ in atTop, a ∈ S n} = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), S n := by
    ext a; simp [Filter.eventually_atTop]
  rw [this]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => hS n

private theorem endOrderMeas_endsCCW {α : Type*} [MeasurableSpace α] (f₁ f₂ f₃ : α → ℕ → ℤ × ℤ)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    MeasurableSet {a | EndsCCW (f₁ a) (f₂ a) (f₃ a)} := by
  unfold EndsCCW
  apply endOrderMeas_eventually (fun n => {a | ∃ k₁ k₂ k₃ : ℕ, IsLastVisit (f₁ a) n k₁ ∧
    IsLastVisit (f₂ a) n k₂ ∧ IsLastVisit (f₃ a) n k₃ ∧
      ArgCCW ⟨((f₁ a k₁).1 : ℝ), ((f₁ a k₁).2 : ℝ)⟩ ⟨((f₂ a k₂).1 : ℝ), ((f₂ a k₂).2 : ℝ)⟩
        ⟨((f₃ a k₃).1 : ℝ), ((f₃ a k₃).2 : ℝ)⟩})
  intro n
  have : {a | ∃ k₁ k₂ k₃ : ℕ, IsLastVisit (f₁ a) n k₁ ∧
    IsLastVisit (f₂ a) n k₂ ∧ IsLastVisit (f₃ a) n k₃ ∧
      ArgCCW ⟨((f₁ a k₁).1 : ℝ), ((f₁ a k₁).2 : ℝ)⟩ ⟨((f₂ a k₂).1 : ℝ), ((f₂ a k₂).2 : ℝ)⟩
        ⟨((f₃ a k₃).1 : ℝ), ((f₃ a k₃).2 : ℝ)⟩} =
      ⋃ k₁ : ℕ, ⋃ k₂ : ℕ, ⋃ k₃ : ℕ, ({a | IsLastVisit (f₁ a) n k₁} ∩
        {a | IsLastVisit (f₂ a) n k₂} ∩ {a | IsLastVisit (f₃ a) n k₃} ∩
        {a | (fun p : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) =>
          ArgCCW ⟨((p.1.1 : ℤ) : ℝ), ((p.1.2 : ℤ) : ℝ)⟩ ⟨((p.2.1.1 : ℤ) : ℝ), ((p.2.1.2 : ℤ) : ℝ)⟩
            ⟨((p.2.2.1 : ℤ) : ℝ), ((p.2.2.2 : ℤ) : ℝ)⟩) (f₁ a k₁, f₂ a k₂, f₃ a k₃)}) := by
    ext a; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨k₁, k₂, k₃, a1, a2, a3, a4⟩; exact ⟨k₁, k₂, k₃, ⟨⟨a1, a2⟩, a3⟩, a4⟩
    · rintro ⟨k₁, k₂, k₃, ⟨⟨a1, a2⟩, a3⟩, a4⟩; exact ⟨k₁, k₂, k₃, a1, a2, a3, a4⟩
  rw [this]
  refine MeasurableSet.iUnion fun k₁ => MeasurableSet.iUnion fun k₂ =>
    MeasurableSet.iUnion fun k₃ => ?_
  refine (((endOrderMeas_lastVisit f₁ h₁ n k₁).inter (endOrderMeas_lastVisit f₂ h₂ n k₂)).inter
    (endOrderMeas_lastVisit f₃ h₃ n k₃)).inter ?_
  have hm : Measurable fun a => (f₁ a k₁, f₂ a k₂, f₃ a k₃) :=
    (endOrderMeas_coord f₁ h₁ k₁).prodMk
      ((endOrderMeas_coord f₂ h₂ k₂).prodMk (endOrderMeas_coord f₃ h₃ k₃))
  exact hm (MeasurableSet.of_discrete (s := {p : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) |
    ArgCCW ⟨((p.1.1 : ℤ) : ℝ), ((p.1.2 : ℤ) : ℝ)⟩ ⟨((p.2.1.1 : ℤ) : ℝ), ((p.2.1.2 : ℤ) : ℝ)⟩
      ⟨((p.2.2.1 : ℤ) : ℝ), ((p.2.2.2 : ℤ) : ℝ)⟩}))

private theorem endOrderMeas_coalesce {α : Type*} [MeasurableSpace α] (f₁ f₂ : α → ℕ → ℤ × ℤ)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    MeasurableSet {a | Coalesce (f₁ a) (f₂ a)} := by
  unfold Coalesce
  have : {a | ∃ i j : ℕ, ∀ k : ℕ, f₁ a (i + k) = f₂ a (j + k)} =
      ⋃ i : ℕ, ⋃ j : ℕ, ⋂ k : ℕ, {a | f₁ a (i + k) = f₂ a (j + k)} := by
    ext a; simp
  rw [this]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k => ?_
  have hm : Measurable fun a => (f₁ a (i + k), f₂ a (j + k)) :=
    (endOrderMeas_coord f₁ h₁ _).prodMk (endOrderMeas_coord f₂ h₂ _)
  exact hm (MeasurableSet.of_discrete (s := {z : (ℤ × ℤ) × (ℤ × ℤ) | z.1 = z.2}))

theorem measurableSet_endsCCW :
    MeasurableSet {p : (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsCCW p.1 p.2.1 p.2.2} :=
  endOrderMeas_endsCCW _ _ _ measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

theorem measurableSet_coalesce :
    MeasurableSet {p : (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | Coalesce p.1 p.2} :=
  endOrderMeas_coalesce _ _ measurable_fst measurable_snd

theorem measurableSet_draft_endsLE {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLE (Gm p.1 0) p.2.1 p.2.2} := by
  have hG : Measurable fun ω => Gm ω 0 := measurable_pi_iff.mpr (hGm 0)
  have hE : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Gm p.1 0 :=
    hG.comp measurable_fst
  have hg : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.1 :=
    measurable_fst.comp measurable_snd
  have hh : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.2 :=
    measurable_snd.comp measurable_snd
  unfold EndsLE
  exact (endOrderMeas_coalesce _ _ hg hh).union
    ((endOrderMeas_coalesce _ _ hg hE).union (endOrderMeas_endsCCW _ _ _ hE hg hh))

end AhlbergHoffman.A2.PartD
