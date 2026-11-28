/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.SiteLists
public import AhlbergHoffman.Strict.R415.P4.Probability.SparseCounting
import Mathlib.Tactic

/-! # Counting all possible marked site lists before selection -/

public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

theorem site_list_card_le {m L : ℕ} (hm : 0 < m) (hmL : m ≤ L + 1)
    (S : Finset (List GridSite)) (hlength : ∀ l ∈ S, l.length = m)
    (hcost : ∀ l ∈ S, siteVisitLength 0 l ≤ L) :
    (S.card : ℝ) ≤ (3 * Real.exp 1 * (L + 1 : ℕ) / m) ^ (2 * m) := by
  classical
  let inc (l : S) (i : Fin m) : GridSite :=
    (siteIncrements 0 l.val).get ⟨i, by rw [siteIncrements_length, hlength l l.property]; exact i.isLt⟩
  have hinc (l : S) : List.ofFn (inc l) = siteIncrements 0 l.val := by
    apply List.ext_getElem
    · rw [List.length_ofFn, siteIncrements_length, hlength l l.property]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  let F (l : S) (i : Fin m × Fin 2) : ℤ := inc l i.1 i.2
  have hF : Function.Injective F := by
    intro l l' heq
    apply Subtype.ext
    apply siteIncrements_injective 0
    rw [← hinc l, ← hinc l']
    congr 1
    funext i j
    exact congrFun heq (i, j)
  let V := univ.image F
  have hcard : V.card = S.card := by
    rw [Finset.card_image_of_injective _ hF, card_univ, Fintype.card_coe]
  have hcostV (v) (hv : v ∈ V) : ∑ i, (v i).natAbs ≤ L := by
    obtain ⟨l, _, rfl⟩ := mem_image.1 hv
    have heq : (∑ i : Fin m × Fin 2, (F l i).natAbs) =
        ((List.ofFn (inc l)).map gridNorm).sum := by
      rw [Fintype.sum_prod_type, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [heq, hinc]
    exact hcost l l.property
  rw [← hcard]
  exact planar_increment_card_le hm hmL V hcostV

end AhlbergHoffman.Strict.R415.P4
