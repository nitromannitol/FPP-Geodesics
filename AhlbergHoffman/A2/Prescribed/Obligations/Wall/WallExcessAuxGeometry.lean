/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.BoundarySwitch
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SideDistance
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLine
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcessAux

/-!
# The side distance along a staircase as a real function

Part II, Section 3.1. On a metric configuration the intrinsic distance `D` of a closed
side of a staircase between two of its vertices is finite (the staircase itself is a walk inside the
side), symmetric, satisfies the triangle inequality, vanishes on the diagonal and satisfies the
four-point inequality. Hence its real part `D m n = (sideDist ω S (ℓ m) (ℓ n)).toReal` satisfies the
hypotheses of the abstract wall excess bounds.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Prescribed

/-- Along a line of the lattice, there is a walk from `ℓ m` to every later vertex `ℓ n` all of whose
vertices are on the line. -/
theorem wallExcess_exists_walk_up {ℓ : ℤ → ℤ × ℤ}
    (hadj : ∀ n : ℤ, Planar.squareLattice.Adj (ℓ n) (ℓ (n + 1))) (m : ℤ) :
    ∀ n : ℤ, m ≤ n → ∃ p : grid.Walk (ℓ m) (ℓ n), ∀ v ∈ p.support, v ∈ Set.range ℓ := by
  intro n hmn
  induction n, hmn using Int.leInduction with
  | base => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ n _ ih =>
    obtain ⟨p, hp⟩ := ih
    have hg : grid.Adj (ℓ n) (ℓ (n + 1)) := by
      rw [AhlbergHoffman.Glue.grid_eq_squareLattice]
      exact hadj n
    refine ⟨p.concat hg, fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hp v hv
    · rw [List.mem_singleton] at hv
      exact ⟨n + 1, hv.symm⟩

/-- The line lies in the closed side `S`, and every two vertices of the line are joined by a walk
inside the line. -/
theorem wallExcess_sideDist_lt_top {ω : Config} {x : ℤ × ℤ} {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w))
    (m n : ℤ) :
    sideDist ω S (staircaseLine x w m) (staircaseLine x w n) < ⊤ := by
  have hadj := (staircaseLine_isLine x w hw).1.adj
  have hsub : Set.range (staircaseLine x w) ⊆ S := by
    rcases hS with rfl | rfl
    · exact range_subset_closedLeftSide _
    · exact range_subset_closedRightSide _
  have key : ∀ m n : ℤ, m ≤ n →
      sideDist ω S (staircaseLine x w m) (staircaseLine x w n) < ⊤ := by
    intro m n hmn
    obtain ⟨p, hp⟩ := wallExcess_exists_walk_up hadj m n hmn
    exact sideDist_lt_top ω S p fun v hv => hsub (hp v hv)
  rcases le_total m n with h | h
  · exact key m n h
  · rw [sideDist_symm ω S]
    exact key n m h

/-- The real side distance along the staircase satisfies the hypotheses of the abstract wall excess
bounds: symmetry, triangle inequality, `D(n, n) = 0` and the four-point inequality. -/
theorem wallExcess_realDist_props {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w))
    (D : ℤ → ℤ → ℝ)
    (hD : ∀ m n : ℤ, D m n = (sideDist ω S (staircaseLine x w m) (staircaseLine x w n)).toReal) :
    (∀ m n : ℤ, D m n = D n m) ∧ (∀ a b c : ℤ, D a c ≤ D a b + D b c) ∧
      (∀ n : ℤ, D n n = 0) ∧
      (∀ a b c d : ℤ, a ≤ b → b ≤ c → c ≤ d → D a d + D b c ≤ D a c + D b d) := by
  have hfin := wallExcess_sideDist_lt_top (ω := ω) hw hS
  have hne : ∀ m n : ℤ,
      sideDist ω S (staircaseLine x w m) (staircaseLine x w n) ≠ ⊤ :=
    fun m n => (hfin m n).ne
  obtain ⟨-, htri, hsymm⟩ := sideDist_attained_triangle ω hω S
  refine ⟨fun m n => ?_, fun a b c => ?_, fun n => ?_, fun a b c d hab hbc hcd => ?_⟩
  · rw [hD, hD, hsymm]
  · rw [hD, hD, hD, ← ENNReal.toReal_add (hne a b) (hne b c)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne a b, hne b c⟩)
      (htri _ (staircaseLine x w b) _)
  · rw [hD, sideDist_self ω (S := S)]
    · simp
    · rcases hS with rfl | rfl
      · exact apply_mem_closedLeftSide _ _
      · exact apply_mem_closedRightSide _ _
  · rw [hD, hD, hD, hD, ← ENNReal.toReal_add (hne a d) (hne b c),
      ← ENNReal.toReal_add (hne a c) (hne b d)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne a c, hne b d⟩)
      (sideDist_four_point ω hω x w hw S hS hab hbc hcd)

end AhlbergHoffman.A2.Prescribed
