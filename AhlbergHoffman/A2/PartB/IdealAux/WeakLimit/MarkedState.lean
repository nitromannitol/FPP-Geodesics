/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Maps

/-!
# Constructing a marked weak-limit state

Pack an environment, a retained path family, an arrow field, and a real cocycle into the
countable-product state space. The unused components of each coordinate are set to zero.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Pack the four marks into one state of the homogeneous countable product. -/
def weakStateMk (ω : Config) (g : WeakVertex → ℕ → WeakVertex)
    (d : WeakVertex → WeakVertex) (b : WeakVertex → WeakVertex → ℝ) : WeakState := fun i =>
  match i with
  | Sum.inl e => (ω e, (0, 0))
  | Sum.inr (Sum.inl (x, n)) => (0, (g x n, 0))
  | Sum.inr (Sum.inr (Sum.inl x)) => (0, (d x, 0))
  | Sum.inr (Sum.inr (Sum.inr (x, y))) => (0, (0, b x y))

@[simp] theorem weakStateEnv_weakStateMk (ω : Config) (g d b) :
    weakStateEnv (weakStateMk ω g d b) = ω := by
  funext e
  rfl

@[simp] theorem weakStateFamily_weakStateMk (ω : Config) (g d b) (x : WeakVertex) :
    weakStateFamily (weakStateMk ω g d b) x = g x := by
  funext n
  rfl

/-- Measurability of a packed state follows from coordinatewise measurability of its marks. -/
theorem measurable_weakStateMk {α : Type*} [MeasurableSpace α]
    {ω : α → Config} {g : α → WeakVertex → ℕ → WeakVertex}
    {d : α → WeakVertex → WeakVertex} {b : α → WeakVertex → WeakVertex → ℝ}
    (hω : Measurable ω) (hg : Measurable g) (hd : ∀ x, Measurable fun a => d a x)
    (hb : ∀ x y, Measurable fun a => b a x y) :
    Measurable (fun a => weakStateMk (ω a) (g a) (d a) (b a)) := by
  apply measurable_pi_iff.2
  intro i
  cases i with
  | inl e =>
      exact ((measurable_pi_apply e).comp hω).prodMk
        (measurable_const.prodMk measurable_const)
  | inr q => cases q with
    | inl p =>
        obtain ⟨x, n⟩ := p
        exact measurable_const.prodMk
          (((measurable_pi_apply n).comp ((measurable_pi_apply x).comp hg)).prodMk
            measurable_const)
    | inr q => cases q with
      | inl x =>
          exact measurable_const.prodMk ((hd x).prodMk measurable_const)
      | inr p =>
          obtain ⟨x, y⟩ := p
          exact measurable_const.prodMk (measurable_const.prodMk (hb x y))

end AhlbergHoffman.A2.PartB.Ideal
