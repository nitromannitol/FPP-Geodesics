/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.Terminal

/-!
# Walk helpers for the bigeodesic extraction

Pathwise facts used by `exists_bigeodesic_of_visits` (Part III, Section 4.4): the vertices of a
walk are Lipschitz in the index (`avoidanceBigeodesic_getVert_lip`), the passage time between two vertices of a
geodesic walk is the sum of the weights between them (`avoidanceBigeodesic_passageTime_window`), the suffix of a
geodesic walk from a vertex is a geodesic (`avoidanceBigeodesic_isGeodesic_copy`), and the escape estimate of
the visited vertex `v` on a walk from `x` to `z` (`avoidanceBigeodesic_visit_far_start`,
`avoidanceBigeodesic_visit_far_end`).
-/

public section

open Set

namespace AhlbergHoffman.A2.Prescribed

/-- The vertices of a walk are Lipschitz in the index, coordinatewise. -/
theorem avoidanceBigeodesic_getVert_lip {u v : ℤ × ℤ} (p : grid.Walk u v) (s t : ℕ) :
    |(p.getVert t).1 - (p.getVert s).1| ≤ (((t : ℤ) - s).natAbs : ℤ) ∧
      |(p.getVert t).2 - (p.getVert s).2| ≤ (((t : ℤ) - s).natAbs : ℤ) := by
  have key : ∀ s t : ℕ, s ≤ t → |(p.getVert t).1 - (p.getVert s).1| ≤ ((t - s : ℕ) : ℤ) ∧
      |(p.getVert t).2 - (p.getVert s).2| ≤ ((t - s : ℕ) : ℤ) := by
    intro s t hst
    have h := R418.Trap.getVert_mem_pathBox (p.drop s) (t - s) (Set.mem_univ _)
    simpa [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hst] using h
  rcases le_total s t with h | h
  · have := key s t h
    rwa [show (((t : ℤ) - s).natAbs : ℤ) = ((t - s : ℕ) : ℤ) by omega]
  · have := key t s h
    rw [abs_sub_comm (p.getVert s).1 (p.getVert t).1, abs_sub_comm (p.getVert s).2 (p.getVert t).2] at this
    rwa [show (((t : ℤ) - s).natAbs : ℤ) = ((s - t : ℕ) : ℤ) by omega]

/-- The passage time between two vertices of a geodesic walk is the sum of the weights between them. -/
theorem avoidanceBigeodesic_passageTime_window {ω : Config} {x y : ℤ × ℤ} {p : grid.Walk x y}
    (hp : IsGeodesic ω p) {s m : ℕ} (h : s + m ≤ p.length) :
    (passageTime ω (p.getVert s) (p.getVert (s + m)) : ℝ) =
      ∑ k ∈ Finset.range m, R418.Exist.wt ω (p.getVert (s + k)) (p.getVert (s + k + 1)) := by
  have hd := R418.Trap.isGeodesic_drop hp s
  have h1 := R418.Trap.passageTime_getVert hd (j := m)
    (by rw [SimpleGraph.Walk.drop_length]; omega)
  simp only [SimpleGraph.Walk.drop_getVert] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_assoc]

/-- A geodesic walk with a transported starting vertex is a geodesic. -/
theorem avoidanceBigeodesic_isGeodesic_copy {ω : Config} {u u' v : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) (h : u = u') : IsGeodesic ω (p.copy h rfl) := by
  subst h
  simpa using hp

/-- The visited vertex `v` of a walk from `x` is within the index `a` of `x`. -/
theorem avoidanceBigeodesic_visit_far_start {x y : ℤ × ℤ} (p : grid.Walk x y) (a : ℕ) :
    |(p.getVert a).1 - x.1| ≤ (a : ℤ) ∧ |(p.getVert a).2 - x.2| ≤ (a : ℤ) := by
  simpa using R418.Trap.getVert_mem_pathBox p a (Set.mem_univ _)

/-- The visited vertex `v` of a walk from `x` to `z` is within the remaining length of `z`. -/
theorem avoidanceBigeodesic_visit_far_end {x z : ℤ × ℤ} (p : grid.Walk x z) {a : ℕ}
    (ha : a ≤ p.length) :
    |(p.getVert a).1 - z.1| ≤ ((p.length - a : ℕ) : ℤ) ∧
      |(p.getVert a).2 - z.2| ≤ ((p.length - a : ℕ) : ℤ) := by
  have h := R418.Trap.getVert_mem_pathBox p.reverse (p.length - a) (Set.mem_univ _)
  simp only [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self ha] at h
  simpa using h

end AhlbergHoffman.A2.Prescribed
