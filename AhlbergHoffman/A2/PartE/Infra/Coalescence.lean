/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.Surface.Coalesce
public import Mathlib.Probability.ConditionalProbability

/-!
# Generic combinatorics of coalescence

The generic part of the interior-graph proposition behind the relation `m ∼₋ n` ("the rays `g_m⁻`,
`g_n⁻` have the same end"):

* `coalesce_equivalence`: coalescence is an equivalence relation on all paths `ℕ → ℤ²`;
* `coalesce_iterate_iff`: trajectories of one successor map coalesce exactly when they meet;
* `disjoint_range_iterate_of_not_coalesce`: trajectories of one successor map that do not coalesce have
  disjoint ranges;
* `rel_eq_univ_of_convex_unbounded`: an equivalence relation on `ℤ` with convex classes, whose class of `0`
  is unbounded on both sides, relates any two integers;
* `measurableSet_coalesce`: the coalescence event of two measurable families of paths is measurable.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.CornerFlux

namespace AhlbergHoffman.A2.PartE

/-! ## S1. Generic combinatorics -/

theorem coalesce_equivalence : Equivalence (fun g h : ℕ → Vertex => Coalesce g h) := by
  refine ⟨fun g => ⟨0, 0, fun k => rfl⟩, ?_, ?_⟩
  · rintro g h ⟨i, j, hij⟩
    exact ⟨j, i, fun k => (hij k).symm⟩
  · rintro g h f ⟨i, j, hij⟩ ⟨j', l, hjl⟩
    rcases le_total j j' with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨i + d, l, fun k => ?_⟩
      have := hij (d + k)
      rw [show i + (d + k) = i + d + k by ring, show j + (d + k) = j + d + k by ring] at this
      rw [this]; exact hjl k
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨i, l + d, fun k => ?_⟩
      have := hjl (d + k)
      rw [show l + (d + k) = l + d + k by ring, show j' + (d + k) = j' + d + k by ring] at this
      rw [hij k]; exact this

/-- For trajectories of one successor map, coalescence is the same as meeting. -/
theorem coalesce_iterate_iff {nx : Vertex → Vertex} {x y : Vertex} :
    Coalesce (fun k => nx^[k] x) (fun k => nx^[k] y) ↔
      ∃ v, (∃ i, nx^[i] x = v) ∧ ∃ j, nx^[j] y = v := by
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨nx^[i] x, ⟨i, rfl⟩, j, by simpa using (h 0).symm⟩
  · rintro ⟨v, ⟨i, rfl⟩, j, hj⟩
    refine ⟨i, j, fun k => ?_⟩
    show nx^[i + k] x = nx^[j + k] y
    rw [Nat.add_comm i k, Nat.add_comm j k, Function.iterate_add_apply, Function.iterate_add_apply, hj]

theorem disjoint_range_iterate_of_not_coalesce {nx : Vertex → Vertex} {x y : Vertex}
    (h : ¬ Coalesce (fun k => nx^[k] x) (fun k => nx^[k] y)) :
    Disjoint (range fun k => nx^[k] x) (range fun k => nx^[k] y) := by
  rw [coalesce_iterate_iff] at h
  rw [Set.disjoint_left]
  rintro v ⟨i, rfl⟩ ⟨j, hj⟩
  exact h ⟨_, ⟨i, rfl⟩, j, hj⟩

/-- Convex classes unbounded on both sides fill `ℤ` (consumer: the trapping lemma of X1/EI4). -/
theorem rel_eq_univ_of_convex_unbounded {r : ℤ → ℤ → Prop} (hr : Equivalence r)
    (hconv : ∀ m₁ n m₂, m₁ < n → n < m₂ → r m₁ m₂ → r m₁ n)
    (hb : ¬ BddBelow {m | r 0 m}) (ha : ¬ BddAbove {m | r 0 m}) : ∀ m n, r m n := by
  have h0 : ∀ n, r 0 n := by
    intro n
    obtain ⟨a, ha', han⟩ : ∃ a ∈ {m | r 0 m}, a < n := by
      by_contra hcon
      push Not at hcon
      exact hb ⟨n, fun m hm => hcon m hm⟩
    obtain ⟨b, hb', hnb⟩ : ∃ b ∈ {m | r 0 m}, n < b := by
      by_contra hcon
      push Not at hcon
      exact ha ⟨n, fun m hm => hcon m hm⟩
    have hab : r a b := hr.trans (hr.symm ha') hb'
    exact hr.trans ha' (hconv a n b han hnb hab)
  intro m n
  exact hr.trans (hr.symm (h0 m)) (h0 n)

/-! ## S2. Measurability of the coalescence event -/

/-! ## S3. Conditioning on an invariant event -/

end AhlbergHoffman.A2.PartE
