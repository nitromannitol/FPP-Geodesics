/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge

/-!
# A test of the wedge: a point of `U_ext` whose four lattice neighbours lie on `Υ`

With `x = (0, -1)`, take the rays

* `R⁻ = (0,-1), (-1,-1), (-1,0), (-2,0), (-3,0), …`,
* `R⁺ = (0,-1), (1,-1), (1,0), (1,1), (0,1), (0,2), (0,3), …`,
* `E = (0,-1), (-1,-1), (-1,0), (-1,1), (-1,2), …` (exterior: `R⁺, E, R⁻` are in counterclockwise order).

The point `z = (0, 0)` lies in `U_ext` (the open unit square `(-1, 0) × (0, 1)` joins it to the
tail of `E`), so it is not in the wedge. A definition of the wedge through lattice walks would put it in the
wedge, because all four lattice neighbours of `z` lie on `Υ`. This file checks that `AhlbergHoffman.A2.wedge`
excludes `z` (`zero_notMem_wedge`). The wedge is defined only on its domain, so the check takes a
configuration `ω` of the metric event for which `R⁻, R⁺, E` are rays
from `x` and the exterior condition as hypotheses (such `ω` exist: weights `1` plus small rationally
independent perturbations on the edges of the three paths and `100` elsewhere; for `n ≥ 1` the last visits to
`K_n` are `(0, n)`, `(-1, n)`, `(-n, 0)`, in strict counterclockwise order); the proof uses only the
geometry of the three paths. Non-default library `AhlbergHoffmanTools`; build with
`lake build AhlbergHoffmanTools.A2.WedgeCounterexample`.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.Audit.WedgeCounterexample

/-- `R⁻`. -/
def Rm (k : ℕ) : ℤ × ℤ := if k = 0 then (0, -1) else if k = 1 then (-1, -1) else (1 - k, 0)

/-- `R⁺`. -/
def Rp (k : ℕ) : ℤ × ℤ :=
  if k = 0 then (0, -1) else if k = 1 then (1, -1) else if k = 2 then (1, 0) else if k = 3 then (1, 1)
  else (0, k - 3)

/-- The exterior reference `E`. -/
def E (k : ℕ) : ℤ × ℤ := if k = 0 then (0, -1) else (-1, k - 2)

private theorem adj_iff (a b : ℤ × ℤ) :
    grid.Adj a b ↔ a ≠ b ∧ (b = a + (1, 0) ∨ b = a + (0, 1) ∨ a = b + (1, 0) ∨ a = b + (0, 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj, or_assoc]

theorem adj_Rm (k : ℕ) : grid.Adj (Rm k) (Rm (k + 1)) := by
  rw [adj_iff]
  rcases k with _ | _ | k <;> simp [Rm, Prod.ext_iff]

theorem adj_Rp (k : ℕ) : grid.Adj (Rp k) (Rp (k + 1)) := by
  rw [adj_iff]
  rcases k with _ | _ | _ | _ | k <;> simp [Rp, Prod.ext_iff]
  omega

theorem adj_E (k : ℕ) : grid.Adj (E k) (E (k + 1)) := by
  rw [adj_iff]
  rcases k with _ | k <;> simp [E, Prod.ext_iff]
  omega

theorem injective_Rm : Function.Injective Rm := by
  intro i j h
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [Rm, Prod.ext_iff] at h ⊢
  omega

theorem injective_Rp : Function.Injective Rp := by
  intro i j h
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
    simp [Rp, Prod.ext_iff] at h ⊢ <;> omega

theorem Rm_ne_Rp : Rm ≠ Rp := fun h => by
  have := congrFun h 1
  simp [Rm, Rp] at this

/-- The vertices `(0, 0)` and `(-1, j)`, `j ≥ 1`, are not vertices of `R⁻` or `R⁺` after the fork. -/
theorem notMem_vertices {z : ℤ × ℤ} (hz : z = (0, 0) ∨ (z.1 = -1 ∧ 1 ≤ z.2)) :
    ¬ ∃ k, ¬ AgreeUpTo Rm Rp (k + 1) ∧ (Rm k = z ∨ Rp k = z) := by
  rintro ⟨k, -, h | h⟩
  · rcases k with _ | _ | k <;> simp [Rm, Prod.ext_iff] at h <;> rcases hz with rfl | hz <;>
      simp_all <;> omega
  · rcases k with _ | _ | _ | _ | k <;> simp [Rp, Prod.ext_iff] at h <;> rcases hz with rfl | hz <;>
      simp_all
    omega

variable {ω : Config} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω (0, -1)) (hRp : Rp ∈ rays ω (0, -1))

include hω hRm hRp in
/-- The vertices `(0, 0)` and `(-1, j)`, `j ≥ 1`, are not on `R⁻` or `R⁺`. -/
theorem notMem_curve {z : ℤ × ℤ} (hz : z = (0, 0) ∨ (z.1 = -1 ∧ 1 ≤ z.2)) :
    toPlane z ∉ wedgeCurve Rm Rp hω hRm hRp Rm_ne_Rp := by
  rw [toPlane_mem_wedgeCurve_iff hω hRm hRp Rm_ne_Rp]
  exact notMem_vertices hz

/-- A point of the plane with no integer coordinate is on no unit lattice edge. -/
theorem notMem_segment_of_adj {a b : ℤ × ℤ} (h : grid.Adj a b) {q : Plane}
    (h0 : ∀ n : ℤ, q.ofLp 0 ≠ n) (h1 : ∀ n : ℤ, q.ofLp 1 ≠ n) : q ∉ segment ℝ (toPlane a) (toPlane b) := by
  intro hq
  obtain ⟨⟨a0, a0'⟩, ⟨a1, a1'⟩⟩ := (mem_segment_of_adj h).1 hq
  have hc : a.1 = b.1 ∨ a.2 = b.2 := by
    rw [adj_iff] at h
    obtain ⟨-, rfl | rfl | rfl | rfl⟩ := h <;> simp
  rcases hc with hc | hc
  · rw [hc, min_self] at a0
    rw [hc, max_self] at a0'
    exact h0 b.1 (le_antisymm a0' a0)
  · rw [hc, min_self] at a1
    rw [hc, max_self] at a1'
    exact h1 b.2 (le_antisymm a1' a1)

include hω hRm hRp in
/-- The diagonal of the open unit square `(-1, 0) × (0, 1)` misses `Υ`. -/
theorem diagonal_subset :
    segment ℝ (toPlane (-1, 1)) (toPlane (0, 0)) ⊆ (wedgeCurve Rm Rp hω hRm hRp Rm_ne_Rp)ᶜ := by
  intro q hq hqc
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hq
  rcases t0.eq_or_lt with rfl | t0
  · exact notMem_curve hω hRm hRp (Or.inr ⟨rfl, le_rfl⟩) (by simpa using hqc)
  rcases t1.eq_or_lt with rfl | t1
  · exact notMem_curve hω hRm hRp (Or.inl rfl) (by simpa using hqc)
  have c0 : ∀ n : ℤ, (toPlane (-1, 1) + t • (toPlane (0, 0) - toPlane (-1, 1))).ofLp 0 ≠ n := by
    intro n hn
    simp [toPlane] at hn
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 0 := by linarith
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 0 := by exact_mod_cast h2
    omega
  have c1 : ∀ n : ℤ, (toPlane (-1, 1) + t • (toPlane (0, 0) - toPlane (-1, 1))).ofLp 1 ≠ n := by
    intro n hn
    simp [toPlane] at hn
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  simp only [wedgeCurve, mem_iUnion, mem_union, exists_prop] at hqc
  obtain ⟨k, -, h | h⟩ := hqc
  · exact notMem_segment_of_adj (adj_Rm k) c0 c1 h
  · exact notMem_segment_of_adj (adj_Rp k) c0 c1 h

include hω hRm hRp in
/-- **The wedge excludes `(0, 0)`**: `(0, 0) ∉ W_x(R⁻, R⁺)` with exterior `E`, for every
configuration of the metric event in which `R⁻, R⁺, E` are rays from `x = (0, -1)` with `E` strictly outside
`[R⁻, R⁺]`. -/
theorem zero_notMem_wedge (hE : E ∈ rays ω (0, -1)) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) :
    ((0, 0) : ℤ × ℤ) ∉ wedge Rm Rp E hω hRm hRp hE hext := by
  have hext' : EndsCCW Rp E Rm := hext.resolve_left Rm_ne_Rp
  have htail : ∀ k ≥ 3, toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hext'.left_ne_right.symm := by
    intro k hk
    refine notMem_curve hω hRm hRp (Or.inr ⟨?_, ?_⟩) <;> simp [E, show k ≠ 0 by omega]
    omega
  have hcomp := wedgeExterior_eq_connectedComponentIn hω hRm hRp hE hext' htail le_rfl
  have hE3 : E 3 = (-1, 1) := by simp [E]
  have hz : toPlane (0, 0) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext' := by
    rw [hcomp, hE3]
    exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ _ _)
      (diagonal_subset hω hRm hRp) (right_mem_segment ℝ _ _)
  rw [mem_wedge_iff_of_notMem_wedgeCurve hω hRm hRp hE hext Rm_ne_Rp
    (notMem_curve hω hRm hRp (Or.inl rfl))]
  rintro (⟨k, hk, hk'⟩ | hz')
  · rcases k with _ | k
    · simp [Rm] at hk'
    · have := hk 1 (by omega)
      simp [Rm, Rp] at this
  · exact hz' hz

end AhlbergHoffman.A2.Audit.WedgeCounterexample

#print axioms AhlbergHoffman.A2.Audit.WedgeCounterexample.zero_notMem_wedge
