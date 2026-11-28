/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.Polygon

/-!
# Passage from polygon inclusion to the finite-scale mean bound

Carathéodory is applied to the generating set, with zero retained until its coefficient is
dropped.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Rate

/-- Polygon inclusion and subadditivity imply the estimate `g x ≤ t + 6 m r`. -/
theorem cost_le_of_mem_polygon (S : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) → ℝ)
    (hg0 : g 0 = 0) (hadd : ∀ x y, g (x + y) ≤ g x + g y)
    (hgpos : ∀ y ∈ S, 0 < g y) {m r t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hg : ∀ y, g y ≤ m * latticeL1 y) (hS : ∀ y ∈ S, latticeL1 y ≤ 2 * r)
    (ht : 0 < t) (x : ℤ × ℤ) (hx : t⁻¹ • toPlane x ∈ polygon S g) :
    g x ≤ t + 6 * m * r := by
  classical
  obtain ⟨T, hT, hcard, hxT⟩ := exists_three_point_convexHull hx
  obtain ⟨w, hw, hsum, hrepr⟩ := Finset.mem_convexHull'.1 hxT
  have hex : ∀ v : T, ∃ y : ℤ × ℤ, y ∈ insert 0 S ∧
      v.val = (g y)⁻¹ • toPlane y ∧ 0 ≤ g y := by
    intro v
    have hv := hT v.property
    rcases hv with hv | ⟨y, hy, hv⟩
    · refine ⟨0, by simp, ?_, by simp [hg0]⟩
      simpa [hg0] using hv
    · exact ⟨y, Finset.mem_insert_of_mem hy, hv.symm, (hgpos y hy).le⟩
  choose y hy hnorm hy0 using hex
  let a (v : T) := t * w v / g (y v)
  have ha v : 0 ≤ a v := div_nonneg (mul_nonneg ht.le (hw v v.property)) (hy0 v)
  have hys v : latticeL1 (y v) ≤ 2 * r := by
    rcases Finset.mem_insert.1 (hy v) with hv | hv
    · simpa [hv, latticeL1, planeL1, toPlane] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr
    · exact hS _ hv
  have hsum' : ∑ v : T, w v = 1 := by
    simpa only [Finset.univ_eq_attach, Finset.sum_attach] using hsum
  have hrepr' : ∑ v : T, w v • v.val = t⁻¹ • toPlane x := by
    change (∑ v ∈ T.attach, (fun u : Plane => w u • u) v.val) = _
    rw [Finset.sum_attach (f := fun u : Plane => w u • u)]
    exact hrepr
  have hx' : toPlane x = ∑ v : T, a v • toPlane (y v) := by
    calc toPlane x = t • (t⁻¹ • toPlane x) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      _ = ∑ v : T, t • (w v • v.val) := by rw [← hrepr', Finset.smul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        calc t • (w v • v.val) = t • (w v • ((g (y v))⁻¹ • toPlane (y v))) :=
              congrArg (fun z : Plane => t • (w v • z)) (hnorm v)
          _ = a v • toPlane (y v) := by
            dsimp [a]
            rw [smul_smul, smul_smul]
            congr 1
  have hbudget : (∑ v : T, a v * g (y v)) ≤ t := by
    have hterm (v : T) : a v * g (y v) ≤ t * w v := by
      by_cases hzero : g (y v) = 0
      · simp only [hzero, mul_zero]
        exact mul_nonneg ht.le (hw v v.property)
      · exact le_of_eq (div_mul_cancel₀ _ hzero)
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hterm v)
    have hsumT : (∑ v : T, t * w v) = t := by rw [← Finset.mul_sum, hsum', mul_one]
    exact hle.trans_eq hsumT
  apply lattice_rounding_cost (by simpa only [Fintype.card_coe] using hcard)
    g hg0 hadd hm hr hg y a ha hy0 hys x hx' hbudget

end AhlbergHoffman.Strict.Rate
