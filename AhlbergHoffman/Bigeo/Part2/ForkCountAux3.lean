/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.RayGlue

/-!
# Fork counting helpers: ray prefixes as paths (topic `ForkCount`)

Darts, edges and the path property of the prefix walk of an injective nearest-neighbour sequence, the
one-step coordinate bounds, and the first exit of an injective path from a box.
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418

namespace AhlbergHoffman.Bigeo.Part2.ForkCount

theorem darts_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    ∀ n, (raySegment g hg i n).darts =
      (List.range n).map fun j => (⟨(g (i + j), g (i + j + 1)), hg (i + j)⟩ : grid.Dart)
  | 0 => by simp [raySegment]
  | n + 1 => by
    rw [raySegment, SimpleGraph.Walk.darts_concat, darts_raySegment g hg i n, List.range_succ,
      List.map_append]
    simp [Nat.add_assoc]

theorem darts_rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (m : ℕ) :
    (Glue.rayPrefix g hg m).darts =
      (List.range m).map fun j => (⟨(g j, g (j + 1)), hg j⟩ : grid.Dart) := by
  simp [Glue.rayPrefix, darts_raySegment]

theorem isPath_rayPrefix {g : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hinj : Function.Injective g) (m : ℕ) : (Glue.rayPrefix g hg m).IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  rw [Glue.support_rayPrefix]
  exact (List.nodup_range).map hinj

theorem adj_coords {a b : ℤ × ℤ} (h : grid.Adj a b) : |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1 := by
  rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj] at h
  have h1 := abs_nonneg (a.1 - b.1)
  have h2 := abs_nonneg (a.2 - b.2)
  constructor <;> omega

theorem coord_le {g : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (k : ℕ) :
    |(g k).1 - (g 0).1| ≤ k ∧ |(g k).2 - (g 0).2| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := adj_coords (hg k)
    obtain ⟨ih1, ih2⟩ := ih
    rw [abs_le] at ih1 ih2 h1 h2
    push_cast
    constructor <;> rw [abs_le] <;> constructor <;> omega

/-- First exit of an injective path from the open box `|·| < R`. -/
theorem exists_exit {g : ℕ → ℤ × ℤ} (hinj : Function.Injective g) (R : ℤ) :
    ∃ k, ¬ (|(g k).1| < R ∧ |(g k).2| < R) := by
  by_contra hno
  push Not at hno
  have hfin : {v : ℤ × ℤ | |v.1| < R ∧ |v.2| < R}.Finite := by
    refine (Set.finite_Icc (-R, -R) (R, R)).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, abs_lt] at hv
    simp only [Set.mem_Icc, Prod.le_def]
    omega
  exact (Set.infinite_of_injective_forall_mem hinj hno) hfin

end AhlbergHoffman.Bigeo.Part2.ForkCount
