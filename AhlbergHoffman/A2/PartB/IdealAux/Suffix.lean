/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.A2.PartA.EndCongrAux

/-!
# Re-rooting the prefix-approximated infimum

At every vertex of an infimum ray, its suffix is still a prefix limit of ideal
rays. Consequently the infimum at that vertex is at or below the suffix.
If the original infimum is outside the ideal, rooted upper closure supplies
the reverse comparison and gives compatibility. The case of an infimum in
the ideal is not asserted here.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem endsIcc_congr_coalesce {L U a L' U' a' : ℕ → ℤ × ℤ}
    (hL : Coalesce L L') (hU : Coalesce U U') (ha : Coalesce a a')
    (hs : EndsIcc L U a) : EndsIcc L' U' a' := by
  rcases hs with hc | hc | ho
  · exact Or.inl (PartA.coalesce_trans (PartA.coalesce_symmetric ha)
      (PartA.coalesce_trans hc hL))
  · exact Or.inr (Or.inl (PartA.coalesce_trans (PartA.coalesce_symmetric ha)
      (PartA.coalesce_trans hc hU)))
  · have h₁ := (PartA.endsCCW_congr_coalesce_aux hL).1 ho
    have h₂ := (PartA.endsCCW_congr_coalesce_aux ha).1 h₁.rotate
    exact Or.inr (Or.inr (((PartA.endsCCW_congr_coalesce_aux hU).1 h₂.rotate).rotate))

/-- Every finite prefix of a suffix of the infimum is still realized by an ideal ray. -/
theorem suffix_prefix_approx {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    (htail : ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
      Coalesce g g' → (g ∈ 𝒰 ↔ g' ∈ 𝒰))
    {x : ℤ × ℤ} {a : ℕ → ℤ × ℤ}
    (happrox : ∀ m, ∃ g ∈ 𝒰, g ∈ rays ω x ∧ AgreeUpTo g a m) (i : ℕ) :
    ∀ m, ∃ g ∈ 𝒰, g ∈ rays ω (a i) ∧ AgreeUpTo g (fun n => a (i + n)) m := by
  intro m
  obtain ⟨g, hgU, hg, hga⟩ := happrox (i + m)
  let g' : ℕ → ℤ × ℤ := fun n => g (i + n)
  have hg' : g' ∈ rays ω (g i) := R418.Trap.mem_rays_suffix hg i
  have hc : Coalesce g g' := ⟨i, 0, fun n => by simp only [Nat.zero_add]; rfl⟩
  have hg'U : g' ∈ 𝒰 := (htail g g'
    (by simpa only [hg.1] using hg) (by simpa only [hg'.1] using hg') hc).1 hgU
  exact ⟨g', hg'U, hga i (by omega) ▸ hg',
    fun n hn => hga (i + n) (by omega)⟩

/-- The rooted cut order is total on rays different from the exterior ray. -/
theorem cut_order_total {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (haE : a ≠ E) (hbE : b ≠ E) :
    (a = b ∨ EndsCCW E a b) ∨ (b = a ∨ EndsCCW E b a) := by
  by_cases hab : a = b
  · exact Or.inl (Or.inl hab)
  rcases PartC.treeSBtw_or_swap (Glue.isRay_planar hω.1 hE.2)
    (Glue.isRay_planar hω.1 ha.2) (Glue.isRay_planar hω.1 hb.2)
    (ha.1.trans hE.1.symm) (hb.1.trans hE.1.symm)
    (Ne.symm haE) hab (Ne.symm hbE) with ho | ho
  · exact Or.inl (Or.inr ((endsCCW_iff_treeSBtw_of_mem_rays hω hE ha hb).2 ho))
  · exact Or.inr (Or.inr ((endsCCW_iff_treeSBtw_of_mem_rays hω hE hb ha).2 ho))

/-- The infimum at a vertex of a selected ray is at or below its suffix. -/
theorem infimum_le_suffix {ω : Config} (hω : IsMetricConfig ω)
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} {𝒰 : Set (ℕ → ℤ × ℤ)}
    (hrefs : ∀ x, FL x ∈ rays ω x ∧ FU x ∈ rays ω x ∧ FE x ∈ rays ω x)
    (hext : ∀ x, EndsCCW (FU x) (FE x) (FL x))
    (hLc : ∀ x y, Coalesce (FL x) (FL y))
    (hUc : ∀ x y, Coalesce (FU x) (FU y))
    (htail : ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
      Coalesce g g' → (g ∈ 𝒰 ↔ g' ∈ 𝒰))
    (hG : ∀ x, G x ∈ rays ω x ∧ EndsIcc (FL x) (FU x) (G x) ∧
      (∀ m, ∃ g ∈ 𝒰, g ∈ rays ω x ∧ AgreeUpTo g (G x) m) ∧
      ∀ g ∈ 𝒰, g ∈ rays ω x → G x = g ∨ EndsCCW (FE x) (G x) g)
    (x : ℤ × ℤ) (i : ℕ) :
    G (G x i) = (fun n => G x (i + n)) ∨
      EndsCCW (FE (G x i)) (G (G x i)) (fun n => G x (i + n)) := by
  let a : ℕ → ℤ × ℤ := fun n => G x (i + n)
  have ha : a ∈ rays ω (G x i) := R418.Trap.mem_rays_suffix (hG x).1 i
  have hca : Coalesce (G x) a := ⟨i, 0, fun n => by simp only [Nat.zero_add]; rfl⟩
  have hasec : EndsIcc (FL (G x i)) (FU (G x i)) a :=
    endsIcc_congr_coalesce (hLc x (G x i)) (hUc x (G x i)) hca (hG x).2.1
  have haE : a ≠ FE (G x i) := fun he =>
    not_endsIcc_exterior hω (hrefs (G x i)).1 (hrefs (G x i)).2.1
      (hrefs (G x i)).2.2 (hext (G x i)) (he ▸ hasec)
  exact cut_lower_bound_of_prefix_approx hω (hrefs (G x i)).2.2 (hG (G x i)).1 ha haE 𝒰
    (suffix_prefix_approx htail (hG x).2.2.1 i) (hG (G x i)).2.2.2

end AhlbergHoffman.A2.PartB.Ideal
