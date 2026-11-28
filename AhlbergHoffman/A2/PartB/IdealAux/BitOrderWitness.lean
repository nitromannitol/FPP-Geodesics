/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BitOrder

/-!
# Order of attached selected rays away from the exterior reference

The comparison for a lower or upper attachment is proved when the witness
misses the exterior ray from the original root. In the general case the
conclusion retains an actual exterior intersection. Thus the hypotheses of
the late-witness lemma are not strengthened to pointwise confinement.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- A finite path prefix fits in an integer box. -/
theorem exists_box_contains_prefix (g : ℕ → ℤ × ℤ) (m : ℕ) :
    ∃ R : ℕ, ∀ i ≤ m, max |(g i).1| |(g i).2| ≤ (R : ℤ) := by
  induction m with
  | zero =>
      obtain ⟨R, hR⟩ := exists_nat_ge (max |(g 0).1| |(g 0).2|)
      exact ⟨R, fun i hi => by simpa only [Nat.eq_zero_of_le_zero hi] using hR⟩
  | succ m ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨S, hS⟩ := exists_nat_ge (max |(g (m + 1)).1| |(g (m + 1)).2|)
      refine ⟨max R S, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact hS.trans (by exact_mod_cast le_max_right R S)
      · exact (hR i (by omega)).trans (by exact_mod_cast le_max_left R S)

/-- A box containing the relevant prefix gives the disjoint-attachment
comparison uniformly in the attachment index and the attached ray. -/
theorem exists_box_attach_order {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {E L a : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (ha : a ∈ rays ω x)
    (ho : EndsCCW E L a) :
    ∃ R : ℕ, ∀ (g : ℕ → ℤ × ℤ) (k : ℕ), g ∈ rays ω (L k) →
      Disjoint (range g) (range E) → Disjoint (range g) (range a) →
      (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) → EndsCCW E g a := by
  obtain ⟨R, hR⟩ := exists_box_contains_prefix L
    (max (splitIndex E L) (splitIndex a L) + 1)
  refine ⟨R, fun g k hg hgE hga hav =>
    endsCCW_of_attach_disjoint hω hE hL ha hg ho hgE hga rfl ?_⟩
  rintro i hi ⟨j, hj⟩
  have hlt := hav j
  rw [hj] at hlt
  exact (not_lt_of_ge (hR i hi)) hlt

/-- The sector's lower boundary is strictly below every other selected ray
in the exterior-cut order. -/
theorem lower_lt_selected {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ} (hne : G x ≠ FL x) :
    EndsCCW (FE x) (FL x) (G x) := by
  rcases (env.hG x).2.1 with hc | hc | ho
  · exact (hne (eq_of_coalesce_of_mem_rays env.metric (env.hG x).1 (env.refs x).1 hc)).elim
  · rw [eq_of_coalesce_of_mem_rays env.metric (env.hG x).1 (env.refs x).2.1 hc]
    exact (env.ext x).rotate
  · exact cut_FL_lt (env.ext x) ho

/-- The selected ray is strictly below the upper boundary unless they coincide. -/
theorem selected_lt_upper {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ} (hne : G x ≠ FU x) :
    EndsCCW (FE x) (G x) (FU x) := by
  rcases (env.hG x).2.1 with hc | hc | ho
  · rw [eq_of_coalesce_of_mem_rays env.metric (env.hG x).1 (env.refs x).1 hc]
    exact (env.ext x).rotate
  · exact (hne (eq_of_coalesce_of_mem_rays env.metric (env.hG x).1 (env.refs x).2.1 hc)).elim
  · exact cut_lt_FU (env.ext x) ho

/-- Lower attachment comparison, retaining an exterior intersection as a third case.
The ideal-membership and rooted-infimum hypotheses are not used to discard this case. -/
theorem lower_order_or_meets_exterior {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ) :
    ∃ R : ℕ, ∀ k : ℕ,
      (∀ i, (R : ℤ) < max |(G (FL x k) i).1| |(G (FL x k) i).2|) →
      Coalesce (G (FL x k)) (G x) ∨ EndsCCW (FE x) (G (FL x k)) (G x) ∨
        ∃ i j, G (FL x k) i = FE x j := by
  classical
  by_cases he : G x = FL x
  · refine ⟨0, fun k _ => Or.inl ?_⟩
    refine ⟨0, k, fun n => ?_⟩
    simpa only [Nat.zero_add, he] using hcompat x k n
  obtain ⟨R, hR⟩ := exists_box_attach_order env.metric (env.refs x).2.2 (env.refs x).1
    (env.hG x).1 (lower_lt_selected env he)
  refine ⟨R, fun k hav => ?_⟩
  by_cases hc : Coalesce (G (FL x k)) (G x)
  · exact Or.inl hc
  have hd := disjoint_of_compat_not_coalesce hcompat hc
  by_cases hE : Disjoint (range (G (FL x k))) (range (FE x))
  · exact Or.inr (Or.inl (hR _ k (env.hG _).1 hE hd hav))
  · obtain ⟨z, ⟨i, hi⟩, ⟨j, hj⟩⟩ := not_disjoint_iff.mp hE
    exact Or.inr (Or.inr ⟨i, j, hi.trans hj.symm⟩)

/-- The corresponding upper attachment comparison has the same explicit exterior case. -/
theorem upper_order_or_meets_exterior {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ) :
    ∃ R : ℕ, ∀ k : ℕ,
      (∀ i, (R : ℤ) < max |(G (FU x k) i).1| |(G (FU x k) i).2|) →
      Coalesce (G x) (G (FU x k)) ∨ EndsCCW (FE x) (G x) (G (FU x k)) ∨
        ∃ i j, G (FU x k) i = FE x j := by
  classical
  by_cases he : G x = FU x
  · refine ⟨0, fun k _ => Or.inl ?_⟩
    refine ⟨k, 0, fun n => ?_⟩
    simpa only [Nat.zero_add, he] using (hcompat x k n).symm
  obtain ⟨R, hR⟩ := exists_box_attach_order env.metric (env.hG x).1 (env.refs x).2.1
    (env.refs x).2.2 (selected_lt_upper env he).rotate
  refine ⟨R, fun k hav => ?_⟩
  by_cases hc : Coalesce (G x) (G (FU x k))
  · exact Or.inl hc
  have hd := disjoint_of_compat_not_coalesce hcompat (fun h => hc (PartA.coalesce_symmetric h))
  by_cases hE : Disjoint (range (G (FU x k))) (range (FE x))
  · exact Or.inr (Or.inl (hR _ k (env.hG _).1 hd hE hav).rotate.rotate)
  · obtain ⟨z, ⟨i, hi⟩, ⟨j, hj⟩⟩ := not_disjoint_iff.mp hE
    exact Or.inr (Or.inr ⟨i, j, hi.trans hj.symm⟩)

end AhlbergHoffman.A2.PartB.Ideal
