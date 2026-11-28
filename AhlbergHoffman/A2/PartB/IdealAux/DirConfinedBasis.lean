/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07Main
public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedArc

/-! # A countable family of balls whose closures miss the west direction -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open Late B07

/-- The original countable ball family, restricted away from the frame's west direction. -/
def confinedBallIdx (A : Plane ≃ₗᵢ[ℝ] Plane) (i : ℕ × ℚ) : Prop :=
  ballIdx i ∧ A.symm (EuclideanSpace.single 0 (-1)) ∉ closure (ballFam i)

/-- These balls separate any point outside a closed set and different from west. -/
theorem exists_confined_ball_sep (A : Plane ≃ₗᵢ[ℝ] Plane)
    {C : Set Plane} (hC : IsClosed C) {u : Plane} (hu : u ∉ C)
    (hw : u ≠ A.symm (EuclideanSpace.single 0 (-1))) :
    ∃ i, confinedBallIdx A i ∧ u ∈ ballFam i ∧ Disjoint (ballFam i) C := by
  let w := A.symm (EuclideanSpace.single 0 (-1))
  let ε := dist u w / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hw)
  have hun : u ∉ C ∪ Metric.closedBall w ε := by
    rintro (h | h)
    · exact hu h
    · have hh : dist u w ≤ ε := h
      dsimp only [ε] at hh hε
      linarith
  obtain ⟨i, hi, hui, hdis⟩ := exists_ball_sep (hC.union Metric.isClosed_closedBall) hun
  refine ⟨i, ⟨hi, ?_⟩, hui, hdis.mono_right subset_union_left⟩
  intro hc
  obtain ⟨v, hvw, hvi⟩ := mem_closure_iff.mp hc (Metric.ball w ε) Metric.isOpen_ball
    (Metric.mem_ball_self hε)
  exact disjoint_left.mp hdis hvi (Or.inr (Metric.ball_subset_closedBall hvw))

/-- Equal hitting patterns on the restricted family determine compact sets missing west. -/
theorem eq_of_confined_hit_pattern (A : Plane ≃ₗᵢ[ℝ] Plane) {K L : Set Plane}
    (hK : IsCompact K) (hL : IsCompact L)
    (hwK : A.symm (EuclideanSpace.single 0 (-1)) ∉ K)
    (hwL : A.symm (EuclideanSpace.single 0 (-1)) ∉ L)
    (hpat : ∀ i, confinedBallIdx A i →
      ((K ∩ ballFam i).Nonempty ↔ (L ∩ ballFam i).Nonempty)) : K = L := by
  have sub : ∀ {K L : Set Plane}, IsClosed L →
      A.symm (EuclideanSpace.single 0 (-1)) ∉ K →
      (∀ i, confinedBallIdx A i → (K ∩ ballFam i).Nonempty → (L ∩ ballFam i).Nonempty) → K ⊆ L := by
    intro K L hc hw hp u hu
    by_contra hn
    obtain ⟨i, hi, hui, hdis⟩ := exists_confined_ball_sep A hc hn
      (fun he => hw (he ▸ hu))
    obtain ⟨v, hvL, hvi⟩ := hp i hi ⟨u, hu, hui⟩
    exact disjoint_left.mp hdis hvi hvL
  exact subset_antisymm (sub hL.isClosed hwK (fun i hi => (hpat i hi).mp))
    (sub hK.isClosed hwL (fun i hi => (hpat i hi).mpr))

/-- Admissible balls satisfy the angular interpolation condition. -/
theorem confined_ball_angW_convex (A : Plane ≃ₗᵢ[ℝ] Plane) {i : ℕ × ℚ}
    (hi : confinedBallIdx A i) :
    ∀ u ∈ ballFam i, ‖u‖ = 1 → ∀ w ∈ ballFam i, ‖w‖ = 1 → ∀ v : Plane, ‖v‖ = 1 →
      angW A u ≤ angW A v → angW A v ≤ angW A w → v ∈ ballFam i := by
  apply ball_angW_convex A hi.1.1 hi.1.2
  intro u hu hmem
  have he : A u = EuclideanSpace.single 0 (-1) := by
    ext j
    fin_cases j
    · have h := congrArg Complex.re hu
      simpa [toC] using h
    · have h := congrArg Complex.im hu
      simpa [toC] using h
  have hw : u = A.symm (EuclideanSpace.single 0 (-1)) := A.eq_symm_apply.mpr he
  exact hi.2 (hw ▸ subset_closure hmem)

end AhlbergHoffman.A2.PartB.Ideal
