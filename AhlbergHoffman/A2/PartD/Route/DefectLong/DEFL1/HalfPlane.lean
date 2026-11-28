/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.Families

/-!
# Choice of the half-plane

An axial or diagonal normal positive on the contact arc, and a translation avoiding a finite edit set.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartD

private theorem defl1_isAxialOrDiagonal_of_mem {n : ℤ × ℤ}
    (hn : n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} :
      Set (ℤ × ℤ))) : IsAxialOrDiagonal n := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IsAxialOrDiagonal]

/-- **Choice of the half-plane.** -/
theorem exists_halfPlane_avoiding_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (F : Finset Edge) :
    ∃ n t : ℤ × ℤ, IsAxialOrDiagonal n ∧
      (∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) ∧
      ∀ e ∈ F, e ∉ edgesIn (fwdHalfPlane n t) := by
  have hsupp : IsSupporting μ r := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x := isShapeNorm_planeRot hP.symmetric.1 hμ
  obtain ⟨n, hn, hpos⟩ := PartA.exists_axialDiagonal_pos_on_contactArc μ hrot hsupp
  have hax := defl1_isAxialOrDiagonal_of_mem hn
  have hv : ∀ e : Edge, ∃ v : ℤ × ℤ, v ∈ (e : Sym2 (ℤ × ℤ)) := fun e =>
    ⟨(e : Sym2 (ℤ × ℤ)).out.1, Sym2.out_fst_mem _⟩
  choose f hf using hv
  set c : ℤ := 1 + ∑ e ∈ F, |n.1 * (f e).1 + n.2 * (f e).2| with hc
  refine ⟨n, (c * n.1, c * n.2), hax, hpos, fun e he hmem => ?_⟩
  have h1 := hmem (f e) (hf e)
  simp only [fwdHalfPlane, halfPlane, Set.mem_ofPred_eq] at h1
  have h2 : |n.1 * (f e).1 + n.2 * (f e).2| ≤ ∑ e ∈ F, |n.1 * (f e).1 + n.2 * (f e).2| :=
    Finset.single_le_sum (f := fun e => |n.1 * (f e).1 + n.2 * (f e).2|)
      (fun _ _ => abs_nonneg _) he
  have h3 : 1 ≤ n.1 * n.1 + n.2 * n.2 := by
    have : n ≠ 0 := hax.1
    by_contra hlt
    push Not at hlt
    have h1' : n.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
    have h2' : n.2 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
    exact this (Prod.ext h1' h2')
  have h4 : 0 ≤ ∑ e ∈ F, |n.1 * (f e).1 + n.2 * (f e).2| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 := le_abs_self (n.1 * (f e).1 + n.2 * (f e).2)
  nlinarith

end AhlbergHoffman.A2.PartD
