/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Monotonicity of the cell mass for the cut order (task FLOWA)

Public copies of the order lemmas of `FlowStabilization` (which are private there): transitivity of the cut
order, change of the cut ray inside an end, and monotonicity of the cell-averaged cut mass.
-/

@[expose] public section

open Set MeasureTheory

namespace AhlbergHoffman.A2.PartD

theorem flowOrd_first {a a' b c : ℕ → ℤ × ℤ} (hc : Coalesce a a') (h : EndsCCW a b c) :
    EndsCCW a' b c :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h)

theorem flowOrd_second {a b b' c : ℕ → ℤ × ℤ} (hc : Coalesce b b') (h : EndsCCW a b c) :
    EndsCCW a b' c :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate).rotate.rotate

theorem flowOrd_third {a b c c' : ℕ → ℤ × ℤ} (hc : Coalesce c c') (h : EndsCCW a b c) :
    EndsCCW a b c' :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate.rotate).rotate

theorem flowOrd_endsLE_left {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce a b) (h : EndsLE E b c) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (PartA.coalesce_trans hc h)
  · exact Or.inr (Or.inl (PartA.coalesce_trans hc h))
  · exact Or.inr (Or.inr (flowOrd_second (PartA.coalesce_symmetric hc) h))

theorem flowOrd_endsLE_right {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce b c) (h : EndsLE E a b) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (PartA.coalesce_trans h hc)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (flowOrd_third hc h))

theorem flowOrd_endsLE_cut {E E' a b : ℕ → ℤ × ℤ} (hc : Coalesce E E') (h : EndsLE E a b) :
    EndsLE E' a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (PartA.coalesce_trans h hc))
  · exact Or.inr (Or.inr (flowOrd_first hc h))

theorem flowOrd_endsLE_trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsLE E a b) (h2 : EndsLE E b c) :
    EndsLE E a c := by
  rcases h1 with h | h | h
  · exact flowOrd_endsLE_left h h2
  · exact Or.inr (Or.inl h)
  · rcases h2 with h2 | h2 | h2
    · exact flowOrd_endsLE_right h2 (Or.inr (Or.inr h))
    · exact absurd (flowOrd_third h2 h).left_ne_right (fun h => h rfl)
    · exact Or.inr (Or.inr (PartB.B09.endsCCW_trans_cut h h2))

theorem flowOrd_cutMass_mono {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {ω : Config} {u : ℤ × ℤ}
    {E g g' : ℕ → ℤ × ℤ} (h : EndsLE E g' g) : cutMass m ω u E g' ≤ cutMass m ω u E g := by
  unfold cutMass
  have hsub : {x | x ∈ rays ω u ∧ EndsLE E x g'} ⊆ {x | x ∈ rays ω u ∧ EndsLE E x g} :=
    fun x hx => ⟨hx.1, flowOrd_endsLE_trans hx.2 h⟩
  exact_mod_cast m.apply_mono hsub

theorem flowOrd_cellMass_mono {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {E : ℕ → ℤ × ℤ} {N : ℕ} {ω : Config} {U v : ℤ × ℤ} {g g' : ℕ → ℤ × ℤ} (h : EndsLE E g' g) :
    cellMass M E N ω U v g' ≤ cellMass M E N ω U v g := by
  have hc : (0 : ℝ) < (boxFinset N).card := by exact_mod_cast card_boxFinset_pos N
  unfold cellMass
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ => flowOrd_cutMass_mono h) hc.le

end AhlbergHoffman.A2.PartD
