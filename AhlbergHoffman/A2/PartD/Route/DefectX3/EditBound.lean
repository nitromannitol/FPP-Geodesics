/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Edge

/-! # Passage times under finite edits (X3 S1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

private theorem defectX3_walkCost_le_add_of_eqOn (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e, e ∉ F → ω e = ω' e) {u w : ℤ × ℤ} (p : grid.Walk u w)
    (hp : p.IsPath) :
    (walkCost ω p : ℝ) ≤ walkCost ω' p + ∑ e ∈ F, |(ω e : ℝ) - ω' e| := by
  classical
  induction F using Finset.induction_on generalizing ω with
  | empty =>
      have heq : ω = ω' := funext fun e => hF e (Finset.notMem_empty e)
      rw [heq]
      simp only [Finset.sum_empty, add_zero, le_refl]
  | @insert e F he ih =>
      let ω₁ := Function.update ω e (ω' e)
      have hagree : ∀ f, f ∉ F → ω₁ f = ω' f := by
        intro f hf
        by_cases hfe : f = e
        · subst f
          exact Function.update_self e (ω' e) ω
        · dsimp only [ω₁]
          rw [Function.update_of_ne hfe]
          exact hF f (fun hmem => (Finset.mem_insert.mp hmem).elim hfe hf)
      have hb := ih ω₁ hagree
      have hsum : (∑ f ∈ F, |(ω₁ f : ℝ) - ω' f|) =
          ∑ f ∈ F, |(ω f : ℝ) - ω' f| := by
        apply Finset.sum_congr rfl
        intro f hf
        have hfe : f ≠ e := fun heq => he (heq ▸ hf)
        rw [show ω₁ f = ω f from Function.update_of_ne hfe (ω' e) ω]
      rw [hsum] at hb
      have hc := R418.Trap.walkCost_raise (ω := ω₁) (ω' := ω) (e := e)
        (fun f hf => (Function.update_of_ne hf (ω' e) ω).symm) p
      have hone : ω₁ e = ω' e := Function.update_self e (ω' e) ω
      rw [hone] at hc
      have hn : p.edges.count (e : Sym2 (ℤ × ℤ)) ≤ 1 :=
        List.nodup_iff_count_le_one.mp hp.edges_nodup _
      have hn' : (p.edges.count (e : Sym2 (ℤ × ℤ)) : ℝ) ≤ 1 := by exact_mod_cast hn
      have hn0 : (0 : ℝ) ≤ p.edges.count (e : Sym2 (ℤ × ℤ)) := Nat.cast_nonneg _
      have hd := le_abs_self ((ω e : ℝ) - ω' e)
      have habs := abs_nonneg ((ω e : ℝ) - ω' e)
      rw [Finset.sum_insert he]
      have hmul : ((ω e : ℝ) - ω' e) * p.edges.count (e : Sym2 (ℤ × ℤ)) ≤
          |(ω e : ℝ) - ω' e| :=
        (mul_le_mul_of_nonneg_right hd hn0).trans
          ((mul_le_mul_of_nonneg_left hn' habs).trans_eq (mul_one _))
      linarith only [hc, hb, hmul]

/-- X3 S1: finite weight variation bounds the change of passage time. -/
theorem passageTime_le_add_of_eqOn (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e, e ∉ F → ω e = ω' e) (u w : ℤ × ℤ) :
    (passageTime ω u w : ℝ) ≤ passageTime ω' u w + ∑ e ∈ F, |(ω e : ℝ) - ω' e| := by
  have : Nonempty (grid.Walk u w) := R418.Exist.nonempty_walk u w
  have hT : (passageTime ω' u w : ℝ) = ⨅ p : grid.Walk u w, (walkCost ω' p : ℝ) :=
    NNReal.coe_iInf _
  have hbound : (passageTime ω u w : ℝ) - ∑ e ∈ F, |(ω e : ℝ) - ω' e| ≤
      ⨅ p : grid.Walk u w, (walkCost ω' p : ℝ) := by
    refine le_ciInf fun p => ?_
    have hp := defectX3_walkCost_le_add_of_eqOn ω ω' F hF p.bypass p.bypass_isPath
    have hle : (passageTime ω u w : ℝ) ≤ walkCost ω p.bypass := by
      exact_mod_cast Glue.passageTime_le ω p.bypass
    have hby : (walkCost ω' p.bypass : ℝ) ≤ walkCost ω' p := by
      exact_mod_cast PartB.Transfer.walkCost_bypass_le ω' p
    linarith only [hp, hle, hby]
  rw [← hT] at hbound
  linarith only [hbound]

end AhlbergHoffman.A2.PartD
