/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.Edge

/-!
# Passage times agree in the lower half-plane: helpers

Source: Part I, (11.1a) and Section 11 (reflection gives the corresponding assertion in H⁻
for -U, since strict depth eventually puts every path below the row of height zero).

A walk all of whose vertices lie in `{y₂ ≤ -1}` has the same cost in two configurations that agree on the edges of
that half-plane, so a geodesic of one configuration confined to the half-plane bounds the passage time of the other.
The confinement `w₂ ≥ x₂ → |w - x| ≤ (ε/2)|x|` from a deep start `x₂ ≤ -ε|x|` forces every vertex of the walk
into the half-plane.

* `DistanceTransferLowerAux.walkCost_eq_of_support`: equal costs of a confined walk;
* `DistanceTransferLowerAux.passageTime_le_of_confined`: the passage time of `ω'` is at most that of `ω`;
* `DistanceTransferLowerAux.support_snd_le_neg_one`: the support of a confined walk from a deep start lies in
  `{y₂ ≤ -1}`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.DistanceTransferLowerAux

open AhlbergHoffman

/-- A walk with all vertices in `{y₂ ≤ -1}` costs the same in two configurations that agree on the edges of
`{y₂ ≤ -1}`. -/
theorem walkCost_eq_of_support {ω ω' : Config}
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e) :
    ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), (∀ w ∈ p.support, w.2 ≤ -1) →
      walkCost ω' p = walkCost ω p
  | _, _, .nil, _ => rfl
  | u, _, .cons (v := v) h p, hs => by
    have hu : u.2 ≤ -1 := hs u (by simp)
    have hv : v.2 ≤ -1 := hs v (by simp [SimpleGraph.Walk.start_mem_support])
    have h1 : ω' ⟨s(u, v), h⟩ = ω ⟨s(u, v), h⟩ := by
      refine hagree ⟨s(u, v), h⟩ ?_
      intro w hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu
      · exact hv
    have h2 : walkCost ω' p = walkCost ω p :=
      walkCost_eq_of_support hagree p fun w hw => hs w (by simp [hw])
    show ω' ⟨s(u, v), h⟩ + walkCost ω' p = ω ⟨s(u, v), h⟩ + walkCost ω p
    rw [h1, h2]

/-- A geodesic of `ω` lying in `{y₂ ≤ -1}` bounds the passage time of any configuration `ω'` agreeing with `ω` on
the edges of `{y₂ ≤ -1}`. -/
theorem passageTime_le_of_confined {ω ω' : Config}
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e)
    {x z : ℤ × ℤ} (p : grid.Walk x z) (hp : IsGeodesic ω p) (hs : ∀ w ∈ p.support, w.2 ≤ -1) :
    passageTime ω' x z ≤ passageTime ω x z := by
  calc passageTime ω' x z ≤ walkCost ω' p := ciInf_le (OrderBot.bddBelow _) p
    _ = walkCost ω p := walkCost_eq_of_support hagree p hs
    _ = passageTime ω x z := hp

/-- The second coordinate of a lattice point is at most the plane norm. -/
theorem snd_le_norm_toPlane (z : ℤ × ℤ) : (z.2 : ℝ) ≤ ‖toPlane z‖ := by
  have h : ‖(toPlane z) 1‖ ≤ ‖toPlane z‖ := PiLp.norm_apply_le (toPlane z) 1
  have h1 : (toPlane z) 1 = (z.2 : ℝ) := by simp [toPlane]
  rw [h1, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- From a deep start `x₂ ≤ -ε R` with `R > 0`, a vertex `w` of a walk satisfying the confinement
`w₂ ≥ x₂ → |w - x| ≤ (ε/2) R` lies in `{y₂ ≤ -1}`. -/
theorem snd_le_neg_one {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {x w : ℤ × ℤ}
    (hx : (x.2 : ℝ) ≤ -(ε * R)) (hconf : x.2 ≤ w.2 → ‖toPlane (w - x)‖ ≤ ε / 2 * R) :
    w.2 ≤ -1 := by
  have hεR : 0 < ε * R := mul_pos hε hR
  have hw : (w.2 : ℝ) < 0 := by
    by_cases hxw : x.2 ≤ w.2
    · have h1 := snd_le_norm_toPlane (w - x)
      have h2 := hconf hxw
      have h3 : (((w - x).2 : ℤ) : ℝ) = (w.2 : ℝ) - x.2 := by simp
      rw [h3] at h1
      nlinarith
    · have : w.2 < x.2 := lt_of_not_ge hxw
      have : (w.2 : ℝ) < x.2 := by exact_mod_cast this
      linarith
  have : w.2 < 0 := by exact_mod_cast hw
  omega

/-- Every vertex of a walk from a deep start `x₂ ≤ -ε R` satisfying the confinement lies in `{y₂ ≤ -1}`. -/
theorem support_snd_le_neg_one {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {x z : ℤ × ℤ}
    (hx : (x.2 : ℝ) ≤ -(ε * R)) (p : grid.Walk x z)
    (hconf : ∀ w ∈ p.support, x.2 ≤ w.2 → ‖toPlane (w - x)‖ ≤ ε / 2 * R) :
    ∀ w ∈ p.support, w.2 ≤ -1 :=
  fun w hw => snd_le_neg_one hε hR hx (hconf w hw)

end AhlbergHoffman.Ordinary.DistanceTransferLowerAux
