/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.DetourCost.Basic
public import AhlbergHoffman.R418.Exist.Rays

/-!
# Nonnegativity of detour costs

Reindex the finite bigeodesic segment sum and use its geodesicity.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace DetourCostAux

theorem sum_int_Ico (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.Ico a (a + n), f i = ∑ k ∈ Finset.range n, f (a + k) := by
  refine Finset.sum_bij' (fun i _ => (i - a).toNat) (fun k _ => a + k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Ico]
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    omega
  · intro k _
    simp only [add_sub_cancel_left, Int.toNat_natCast]
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    congr 1
    omega

theorem segmentTime_eq_passageTime (ω : Config) (q : ℤ → Vertex)
    (hq : IsBigeodesic ω q) (r s : ℕ) :
    segmentTime ω q hq r s = passageTime ω (q (-(r : ℤ))) (q (s : ℤ)) := by
  obtain ⟨ha, hg⟩ := hq (-(r : ℤ))
  have he := hg 0 (r + s)
  have hend : -(r : ℤ) + ↑(r + s) = (s : ℤ) := by omega
  unfold IsGeodesic at he
  have he' := congrArg (fun t : NNReal => (t : ℝ)) he
  rw [R418.Exist.walkCost_raySegment] at he'
  dsimp only at he'
  simp only [Nat.zero_add, Nat.cast_zero, add_zero, hend] at he'
  rw [← he']
  unfold segmentTime
  have h : (s : ℤ) = -(r : ℤ) + (r + s : ℕ) := by omega
  rw [h, sum_int_Ico]
  apply Finset.sum_congr rfl
  intro k hk
  congr 2
  apply Subtype.ext
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

end DetourCostAux

theorem Route.F400 : Stmt.F400 := by
  intro ω q hq k m hm
  unfold detourCost
  refine le_iInf fun r => le_iInf fun s => le_iInf fun _ =>
    le_iInf fun π => le_iInf fun _ => le_iInf fun _ => ?_
  have h : (passageTime ω (q (-(r : ℤ))) (q (s : ℤ)) : ℝ) ≤ (walkCost ω π : ℝ) :=
    NNReal.coe_le_coe.mpr (Shape.passageTime_le_walkCost ω π)
  rw [← DetourCostAux.segmentTime_eq_passageTime ω q hq r s] at h
  exact EReal.coe_nonneg.mpr (sub_nonneg.mpr h)

end AhlbergHoffman.A2.PartF
