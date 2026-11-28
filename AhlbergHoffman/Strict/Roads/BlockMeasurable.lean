/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockWalk
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurability of finite-patch concatenation

The finite walks carry the discrete sigma algebra. Integer block labels are
measurable by their exact start/end inequalities, rather than by an assumed
measurability of an infinite choice operation.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_integer_eval {α : Type*} [MeasurableSpace α]
    {f : Ω → ℤ → α} (hf : ∀ k, Measurable fun ω => f ω k)
    {k : Ω → ℤ} (hk : Measurable k) : Measurable (fun ω => f ω (k ω)) := by
  have he : Measurable (fun q : (ℤ → α) × ℤ => q.1 q.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact he.comp ((Measurable.of_eval hf).prodMk hk)

theorem measurable_blockStart {l : Ω → ℤ → ℕ+}
    (hl : ∀ k, Measurable fun ω => (l ω k : ℕ)) (k : ℤ) :
    Measurable (fun ω => blockStart (l ω) k) := by
  classical
  have hc (j : ℤ) : Measurable (fun ω => (l ω j : ℤ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (hl j)
  unfold blockStart
  split_ifs <;> fun_prop

theorem measurable_blockIndex {l : Ω → ℤ → ℕ+}
    (hl : ∀ k, Measurable fun ω => (l ω k : ℕ)) (i : ℤ) :
    Measurable (fun ω => blockIndex (l ω) i) := by
  apply measurable_to_countable'
  intro k
  have he : {ω | blockIndex (l ω) i = k} =
      {ω | blockStart (l ω) k ≤ i} ∩ {ω | i < blockStart (l ω) (k + 1)} := by
    ext ω
    exact blockIndex_eq_iff (l ω) i k
  change MeasurableSet {ω | blockIndex (l ω) i = k}
  rw [he]
  exact (measurableSet_le (measurable_blockStart hl k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_blockStart hl (k + 1)))

theorem measurable_blockNominal {l : Ω → ℤ → ℕ+}
    (hl : ∀ k, Measurable fun ω => (l ω k : ℕ)) (i : ℤ) :
    Measurable (fun ω => blockNominal (l ω) i) := by
  have hk := measurable_blockIndex hl i
  have hstart := measurable_integer_eval (fun j => measurable_blockStart hl j) hk
  have hlen := measurable_integer_eval hl hk
  have hcast : Measurable (fun j : ℤ => (j : ℝ)) := measurable_of_countable _
  have hcast' : Measurable (fun j : ℕ => (j : ℝ)) := measurable_of_countable _
  exact (hcast.comp hk).add ((hcast.comp (measurable_const.sub hstart)).div (hcast'.comp hlen))

theorem measurable_blockClock {l : Ω → ℤ → ℕ+}
    (hl : ∀ k, Measurable fun ω => (l ω k : ℕ)) :
    Measurable (fun ω => blockClock (l ω)) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  change Measurable (fun ω => interpolateSequence (blockNominal (l ω)) x)
  unfold interpolateSequence
  exact (measurable_const.mul (measurable_blockNominal hl _)).add
    (measurable_const.mul (measurable_blockNominal hl _))

local instance (z : ℤ × ℤ) : MeasurableSpace (grid.Walk 0 z) := ⊤
local instance (z : ℤ × ℤ) : Countable (grid.Walk 0 z) :=
  Function.Injective.countable (f := fun path : grid.Walk 0 z => path.support)
    SimpleGraph.Walk.support_injective

variable {z : ℤ × ℤ} (hz : z ≠ 0) {π : Ω → ℤ → grid.Walk 0 z}

theorem measurable_patchLengths (hπ : ∀ k, Measurable fun ω => π ω k) (k : ℤ) :
    Measurable (fun ω => (patchLengths hz (π ω) k : ℕ)) :=
  (measurable_of_countable (fun path : grid.Walk 0 z => path.length)).comp (hπ k)

theorem measurable_blockVertex (hπ : ∀ k, Measurable fun ω => π ω k) (i : ℤ) :
    Measurable (fun ω => blockVertex hz (π ω) i) := by
  have hl := measurable_patchLengths hz hπ
  have hk := measurable_blockIndex hl i
  have hp := measurable_integer_eval hπ hk
  have hstart := measurable_integer_eval (fun k => measurable_blockStart hl k) hk
  have hoff : Measurable (fun ω => (i - blockStart (patchLengths hz (π ω))
      (blockIndex (patchLengths hz (π ω)) i)).toNat) :=
    (measurable_of_countable Int.toNat).comp (measurable_const.sub hstart)
  have hv : Measurable (fun q : (grid.Walk 0 z) × ℕ => q.1.getVert q.2) := measurable_of_countable _
  have hshift : Measurable (fun k : ℤ => k • z) := measurable_of_countable _
  exact (hv.comp (hp.prodMk hoff)).add (hshift.comp hk)

theorem measurable_concatenatedWalk (hπ : ∀ k, Measurable fun ω => π ω k) :
    Measurable (fun ω => (concatenatedWalk hz (π ω)).1) :=
  (Measurable.of_eval (measurable_blockVertex hz hπ)).prodMk
    (measurable_blockClock (measurable_patchLengths hz hπ))

end AhlbergHoffman.Strict.Roads
