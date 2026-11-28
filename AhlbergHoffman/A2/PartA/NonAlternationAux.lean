/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Trap.Walk
import Mathlib.Tactic.Linarith

/-!
# Connected strict level sets of a passage-time difference

These are deterministic metric inequalities. The sublevel estimate concerns
geodesics from the first root, and the superlevel estimate geodesics from the
second root.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

theorem passageTime_add_of_mem_support {ω : Config} {x z w : ℤ × ℤ}
    (p : grid.Walk x z) (hp : IsGeodesic ω p) (hw : w ∈ p.support) :
    (passageTime ω x w : ℝ) + passageTime ω w z = passageTime ω x z := by
  obtain ⟨n, hn, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  have ht := R418.Trap.isGeodesic_take hp n
  have hd := R418.Trap.isGeodesic_drop hp n
  have he := R418.Trap.walkCost_take_add_drop ω p n
  rw [ht, hd, hp, hn] at he
  exact_mod_cast he

theorem passageTime_sub_le_of_mem_support {ω : Config} {x y z w : ℤ × ℤ}
    (p : grid.Walk x z) (hp : IsGeodesic ω p) (hw : w ∈ p.support) :
    (passageTime ω x w : ℝ) - passageTime ω y w ≤
      (passageTime ω x z : ℝ) - passageTime ω y z := by
  have he := passageTime_add_of_mem_support p hp hw
  have ht : (passageTime ω y z : ℝ) ≤ passageTime ω y w + passageTime ω w z := by
    exact_mod_cast Shape.passageTime_triangle ω y w z
  linarith only [he, ht]

theorem passageTime_sub_ge_of_mem_support {ω : Config} {x y z w : ℤ × ℤ}
    (p : grid.Walk y z) (hp : IsGeodesic ω p) (hw : w ∈ p.support) :
    (passageTime ω x z : ℝ) - passageTime ω y z ≤
      (passageTime ω x w : ℝ) - passageTime ω y w := by
  have h := passageTime_sub_le_of_mem_support (y := x) p hp hw
  linarith only [h]

theorem exists_walk_in_passageTime_sub_lt {ω : Config} (hω : IsMetricConfig ω)
    (x y : ℤ × ℤ) (s : ℝ) {u v : ℤ × ℤ}
    (hu : (passageTime ω x u : ℝ) - passageTime ω y u < s)
    (hv : (passageTime ω x v : ℝ) - passageTime ω y v < s) :
    ∃ p : grid.Walk u v, ∀ w ∈ p.support,
      (passageTime ω x w : ℝ) - passageTime ω y w < s := by
  obtain ⟨p, hp, _⟩ := hω.2.2 x u
  obtain ⟨q, hq, _⟩ := hω.2.2 x v
  refine ⟨p.reverse.append q, fun w hw => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with hw | hw
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    exact (passageTime_sub_le_of_mem_support p hp hw).trans_lt hu
  · exact (passageTime_sub_le_of_mem_support q hq hw).trans_lt hv

theorem exists_walk_in_passageTime_sub_gt {ω : Config} (hω : IsMetricConfig ω)
    (x y : ℤ × ℤ) (s : ℝ) {u v : ℤ × ℤ}
    (hu : s < (passageTime ω x u : ℝ) - passageTime ω y u)
    (hv : s < (passageTime ω x v : ℝ) - passageTime ω y v) :
    ∃ p : grid.Walk u v, ∀ w ∈ p.support,
      s < (passageTime ω x w : ℝ) - passageTime ω y w := by
  obtain ⟨p, hp, _⟩ := hω.2.2 y u
  obtain ⟨q, hq, _⟩ := hω.2.2 y v
  refine ⟨p.reverse.append q, fun w hw => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with hw | hw
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    exact hu.trans_le (passageTime_sub_ge_of_mem_support p hp hw)
  · exact hv.trans_le (passageTime_sub_ge_of_mem_support q hq hw)

end AhlbergHoffman.A2.PartA
