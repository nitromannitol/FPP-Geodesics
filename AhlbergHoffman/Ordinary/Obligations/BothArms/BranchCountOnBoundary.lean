/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import Mathlib.Data.Set.Card.Arithmetic
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchSitesInTree
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchCountOnBoundaryAuxGeometry

/-!
# Branching sites in a box lie in trees rooted on the boundary

Source: Part I, Section 10 (a branch in Q_n of two physical lines is a branch of one tree T_a: trace the common past to its first visit a to ∂Q_{2n}, and each forward path to its first visit to the same boundary).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Branching sites in a box lie in trees rooted on the boundary** (Part I, Section 10). Assume unique finite geodesics.
For `n ≥ 1`, the number of branching vertices in the box of sup-norm radius `n` is at most the sum, over the boundary
sites `a` of the box of radius `2n`, of the number of retained endpoints of `a` minus one, where `b` on that boundary is
retained for `a` if some injective bigeodesic passes through `a` and then through `b`. -/
theorem encard_branching_le_sum (ω : Config) (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (n : ℕ) (hn : 1 ≤ n) :
    {x : ℤ × ℤ | Shape.supNorm x ≤ n ∧ ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1}.encard ≤
      ((∑ a ∈ (Shape.box (2 * n)).filter (fun a => Shape.supNorm a = 2 * n),
        ({b : ℤ × ℤ | Shape.supNorm b = 2 * n ∧ ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧
          ∃ i j : ℤ, i < j ∧ g i = a ∧ g j = b}.ncard - 1) : ℕ) : ℕ∞) := by
  classical
  let A := (Shape.box (2 * n)).filter (fun a => Shape.supNorm a = 2 * n)
  have hsub : {x : ℤ × ℤ | Shape.supNorm x ≤ n ∧ ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧
      IsBigeodesic ω p ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧
      (∀ i : ℤ, i ≤ 0 → p i = q i) ∧ p 1 ≠ q 1} ⊆
      ⋃ a ∈ A, BranchCountOnBoundaryAux.branchSet ω a
        (BranchCountOnBoundaryAux.retFinset ω (2 * n) a) := by
    rintro x ⟨hx, hX⟩
    obtain ⟨a, ha, hxa⟩ := BranchCountOnBoundaryAux.exists_boundary_root hn hx hX
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Shape.mem_box ha.le, ha⟩) hxa
  calc _ ≤ (⋃ a ∈ A, BranchCountOnBoundaryAux.branchSet ω a
        (BranchCountOnBoundaryAux.retFinset ω (2 * n) a)).encard := Set.encard_le_encard hsub
    _ ≤ ∑ a ∈ A, (BranchCountOnBoundaryAux.branchSet ω a
        (BranchCountOnBoundaryAux.retFinset ω (2 * n) a)).encard :=
      Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ a ∈ A, (((BranchCountOnBoundaryAux.retFinset ω (2 * n) a).card - 1 : ℕ) : ℕ∞) :=
      Finset.sum_le_sum fun a _ => encard_branchSites_le ω huniq a _
    _ = _ := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [BranchCountOnBoundaryAux.retFinset_card]
      rfl

end AhlbergHoffman.Ordinary
