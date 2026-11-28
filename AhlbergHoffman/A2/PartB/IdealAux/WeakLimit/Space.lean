/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The marked state space for the stationary limit

The state space is a countable product. Its coordinates store the environment, the full family of
paths, arrows, and a real cocycle. Each coordinate contains all three value types; only the
indicated component is read. This keeps the countable product homogeneous and the path marks
discrete through weak limits.
-/

@[expose] public section

open scoped NNReal PiCountable

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Lattice vertices. -/
abbrev WeakVertex := ℤ × ℤ

/-- Indices for the environment, family, arrows, and cocycle coordinates. -/
abbrev WeakIndex := Edge ⊕ ((WeakVertex × ℕ) ⊕ (WeakVertex ⊕ (WeakVertex × WeakVertex)))

/-- One coordinate stores a weight, a lattice vertex, and a real number. -/
abbrev WeakCoord := ℝ≥0 × WeakVertex × ℝ

noncomputable instance weakIndexEncodable : Encodable WeakIndex :=
  Encodable.ofCountable WeakIndex

/-- The marked state space. -/
abbrev WeakState := ∀ _ : WeakIndex, WeakCoord

noncomputable instance weakStateMetric : MetricSpace WeakState := PiCountable.metricSpace

noncomputable instance weakStateBorel : BorelSpace WeakState := Pi.borelSpace

@[simp] abbrev weakWeightIndex (e : Edge) : WeakIndex := Sum.inl e

@[simp] abbrev weakFamilyIndex (x : WeakVertex) (n : ℕ) : WeakIndex :=
  Sum.inr (Sum.inl (x, n))

@[simp] abbrev weakArrowIndex (x : WeakVertex) : WeakIndex :=
  Sum.inr (Sum.inr (Sum.inl x))

@[simp] abbrev weakCocycleIndex (x y : WeakVertex) : WeakIndex :=
  Sum.inr (Sum.inr (Sum.inr (x, y)))

/-- Read the environment coordinate from a state. -/
def weakStateEnv (w : WeakState) : Config := fun e => (w (weakWeightIndex e)).1

/-- Read the retained path family from a state. -/
def weakStateFamily (w : WeakState) : WeakVertex → ℕ → WeakVertex :=
  fun x n => (w (weakFamilyIndex x n)).2.1

/-- Read the arrow displacement field from a state. -/
def weakStateArrow (w : WeakState) : WeakVertex → WeakVertex :=
  fun x => (w (weakArrowIndex x)).2.1

/-- Read the cocycle coordinates from a state. -/
def weakStateCocycle (w : WeakState) : WeakVertex → WeakVertex → ℝ :=
  fun x y => (w (weakCocycleIndex x y)).2.2

/-- Joint translation of all marked coordinates. -/
def weakStateShift (z : WeakVertex) (w : WeakState) : WeakState := fun i =>
  match i with
  | Sum.inl e => w (weakWeightIndex (Bridge.edgeShift z e))
  | Sum.inr (Sum.inl (x, n)) =>
      let q := w (weakFamilyIndex (x + z) n)
      (q.1, q.2.1 - z, q.2.2)
  | Sum.inr (Sum.inr (Sum.inl x)) => w (weakArrowIndex (x + z))
  | Sum.inr (Sum.inr (Sum.inr (x, y))) => w (weakCocycleIndex (x + z) (y + z))

@[simp] theorem weakStateEnv_shift (z : WeakVertex) (w : WeakState) :
    weakStateEnv (weakStateShift z w) = latticeShift z (weakStateEnv w) := by
  funext e
  rfl

@[simp] theorem weakStateFamily_shift (z : WeakVertex) (w : WeakState)
    (x : WeakVertex) (n : ℕ) :
    weakStateFamily (weakStateShift z w) x n = weakStateFamily w (x + z) n - z := by
  rfl

@[simp] theorem weakStateArrow_shift (z : WeakVertex) (w : WeakState) (x : WeakVertex) :
    weakStateArrow (weakStateShift z w) x = weakStateArrow w (x + z) := rfl

@[simp] theorem weakStateCocycle_shift (z : WeakVertex) (w : WeakState)
    (x y : WeakVertex) :
    weakStateCocycle (weakStateShift z w) x y = weakStateCocycle w (x + z) (y + z) := rfl

theorem weakStateShift_zero (w : WeakState) : weakStateShift 0 w = w := by
  funext i
  cases i with
  | inl e => rw [weakStateShift, Bridge.edgeShift_zero, Equiv.Perm.one_apply]
  | inr q => cases q with
    | inl p =>
        obtain ⟨x, n⟩ := p
        simp [weakStateShift, weakFamilyIndex]
    | inr q => cases q with
      | inl x => simp [weakStateShift, weakArrowIndex]
      | inr p =>
          obtain ⟨x, y⟩ := p
          simp [weakStateShift, weakCocycleIndex]

theorem weakStateShift_add (z v : WeakVertex) (w : WeakState) :
    weakStateShift (z + v) w = weakStateShift z (weakStateShift v w) := by
  funext i
  cases i with
  | inl e =>
      simp only [weakStateShift, weakWeightIndex]
      rw [add_comm z v, Bridge.edgeShift_add, Equiv.Perm.mul_apply]
  | inr q => cases q with
    | inl p =>
        obtain ⟨x, n⟩ := p
        simp only [weakStateShift, weakFamilyIndex]
        congr 2 <;> abel
    | inr q => cases q with
      | inl x =>
          simp only [weakStateShift, weakArrowIndex]
          congr 1
          abel
      | inr p =>
          obtain ⟨x, y⟩ := p
          simp only [weakStateShift, weakCocycleIndex]
          congr 1
          abel

private theorem continuous_weakFamilyCoordShift (z : WeakVertex) :
    Continuous (fun q : WeakCoord => (q.1, q.2.1 - z, q.2.2)) := by
  exact continuous_prodMk.mpr ⟨continuous_fst, continuous_prodMk.mpr ⟨
    (continuous_fst.comp continuous_snd).sub continuous_const,
    continuous_snd.comp continuous_snd⟩⟩

theorem continuous_weakStateShift (z : WeakVertex) : Continuous (weakStateShift z) := by
  apply continuous_pi
  intro i
  cases i with
  | inl e => exact continuous_apply (weakWeightIndex (Bridge.edgeShift z e))
  | inr q => cases q with
    | inl p =>
        obtain ⟨x, n⟩ := p
        exact (continuous_weakFamilyCoordShift z).comp (continuous_apply (weakFamilyIndex (x + z) n))
    | inr q => cases q with
      | inl x => exact continuous_apply (weakArrowIndex (x + z))
      | inr p =>
          obtain ⟨x, y⟩ := p
          exact continuous_apply (weakCocycleIndex (x + z) (y + z))

end AhlbergHoffman.A2.PartB.Ideal
