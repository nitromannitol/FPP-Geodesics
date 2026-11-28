/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BitOrderWitness
public import AhlbergHoffman.A2.PartB.LateAux.Sector
public import AhlbergHoffman.A2.PartC.WedgeAux.Sides

/-!
# Order of confined late witnesses

A strictly exterior reference meets the closed pointwise sector only in a
finite prefix. A confined witness avoiding a box containing that prefix
therefore misses the exterior reference. The attachment comparison then
gives coalescence or the required strict order, with no exterior-contact case.

These are deterministic theorems. The existence of confined witnesses is a
premise of the bit argument.
-/

@[expose] public section

open Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Beyond its two boundary split indices, an exterior ray is outside the
closed pointwise sector. All three rays have the same root. -/
theorem not_inSector_exterior_of_split_lt {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U E : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW U E L) {n : ℕ}
    (hLn : splitIndex E L < n) (hUn : splitIndex E U < n) :
    ¬ Late.InSector L U (E n) := by
  have hnL : E n ∉ range L := by
    rintro ⟨j, hj⟩
    exact (Glue.treeLike_of_mem_rays hω.2.2 hE hL).ne_of_lt_left
      (hE.1.trans hL.1.symm) hext.distinct.2.1 hLn hj.symm
  have hnU : E n ∉ range U := by
    rintro ⟨j, hj⟩
    exact (Glue.treeLike_of_mem_rays hω.2.2 hE hU).ne_of_lt_left
      (hE.1.trans hU.1.symm) hext.distinct.1.symm hUn hj.symm
  rintro (h | h | h)
  · exact hnL h
  · exact hnU h
  · have htree := (PartC.treeSBtw_iff_isRightOf_lineOfRays hω hL hU hE
      hext.left_ne_right.symm (fun hn => hn.elim hnL hnU)).mpr h
    have ho := (PartC.endsCCW_iff_treeSBtw hω hL hE hU
      hext.distinct.2.1.symm hext.distinct.1.symm hext.left_ne_right.symm).mpr htree
    exact hext.rotate.rotate.not_swap ho

/-- Every contact of an exterior reference with the pointwise sector lies
in one fixed box. -/
theorem exists_box_exterior_sector {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U E : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW U E L) :
    ∃ R : ℕ, ∀ n, Late.InSector L U (E n) →
      max |(E n).1| |(E n).2| ≤ (R : ℤ) := by
  obtain ⟨R, hR⟩ := exists_box_contains_prefix E (max (splitIndex E L) (splitIndex E U))
  refine ⟨R, fun n hn => hR n ?_⟩
  by_contra h
  exact not_inSector_exterior_of_split_lt hω hL hU hE hext (by omega) (by omega) hn

/-- A confined sequence avoiding this fixed box misses the entire exterior
reference, including its finite common prefixes with the boundaries. -/
theorem exists_box_confined_disjoint_exterior {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U E : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW U E L) :
    ∃ R : ℕ, ∀ a : ℕ → ℤ × ℤ,
      (∀ i, Late.InSector L U (a i)) →
      (∀ i, (R : ℤ) < max |(a i).1| |(a i).2|) →
      Disjoint (range a) (range E) := by
  obtain ⟨R, hR⟩ := exists_box_exterior_sector hω hL hU hE hext
  refine ⟨R, fun a hconf hav => disjoint_left.mpr ?_⟩
  rintro z ⟨i, rfl⟩ ⟨j, hj⟩
  exact (not_lt_of_ge (hR j (hj.symm ▸ hconf i))) (hj ▸ hav i)

/-- Lemma W′ for a lower selected witness. The cutoff is one box depending
only on the comparison root; every attachment index is allowed. -/
theorem late_lower_order_confined {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ) :
    ∃ R : ℕ, ∀ k : ℕ,
      (∀ i, Late.InSector (FL x) (FU x) (G (FL x k) i)) →
      (∀ i, (R : ℤ) < max |(G (FL x k) i).1| |(G (FL x k) i).2|) →
      Coalesce (G (FL x k)) (G x) ∨ EndsCCW (FE x) (G (FL x k)) (G x) := by
  obtain ⟨R, hR⟩ := lower_order_or_meets_exterior env hcompat x
  obtain ⟨S, hS⟩ := exists_box_confined_disjoint_exterior env.metric
    (env.refs x).1 (env.refs x).2.1 (env.refs x).2.2 (env.ext x)
  refine ⟨max R S, fun k hconf hav => ?_⟩
  have hdisj := hS _ hconf (fun i => lt_of_le_of_lt
    (by exact_mod_cast le_max_right R S) (hav i))
  rcases hR k (fun i => lt_of_le_of_lt
      (by exact_mod_cast le_max_left R S) (hav i)) with hc | ho | ⟨i, j, hij⟩
  · exact Or.inl hc
  · exact Or.inr ho
  · exact False.elim (disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, hij.symm⟩)

/-- The upper dual of Lemma W′, with the same pointwise confinement and
fixed-box interpretation. -/
theorem late_upper_order_confined {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ) :
    ∃ R : ℕ, ∀ k : ℕ,
      (∀ i, Late.InSector (FL x) (FU x) (G (FU x k) i)) →
      (∀ i, (R : ℤ) < max |(G (FU x k) i).1| |(G (FU x k) i).2|) →
      Coalesce (G x) (G (FU x k)) ∨ EndsCCW (FE x) (G x) (G (FU x k)) := by
  obtain ⟨R, hR⟩ := upper_order_or_meets_exterior env hcompat x
  obtain ⟨S, hS⟩ := exists_box_confined_disjoint_exterior env.metric
    (env.refs x).1 (env.refs x).2.1 (env.refs x).2.2 (env.ext x)
  refine ⟨max R S, fun k hconf hav => ?_⟩
  have hdisj := hS _ hconf (fun i => lt_of_le_of_lt
    (by exact_mod_cast le_max_right R S) (hav i))
  rcases hR k (fun i => lt_of_le_of_lt
      (by exact_mod_cast le_max_left R S) (hav i)) with hc | ho | ⟨i, j, hij⟩
  · exact Or.inl hc
  · exact Or.inr ho
  · exact False.elim (disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, hij.symm⟩)

end AhlbergHoffman.A2.PartB.Ideal
