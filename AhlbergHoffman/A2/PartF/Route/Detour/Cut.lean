/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour

/-! # Leaving the detour window
The result is conditional on the exact lowering identity.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F417 (hF416 : Stmt.F416) : Stmt.F417 := by
  intro I Pstar M δ hδ E₁ E₂ hE₁ hE₂ ω q hq e s hs hdrop j hj hje
  rw [hE₁] at hq
  obtain ⟨hq, hlo, hhi⟩ := hq
  obtain ⟨hq', heq⟩ := hF416 ω e s hs hq hj hje
  have hbot : detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length ≠ ⊥ :=
    ne_bot_of_gt ((EReal.bot_lt_coe _).trans hlo)
  have htop : detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length ≠ ⊤ :=
    ne_top_of_lt (hhi.trans (EReal.coe_lt_top _))
  have hd := EReal.coe_toReal htop hbot
  let d := (detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length).toReal
  have hdreal : detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length = (d : EReal) := hd.symm
  rw [hdreal] at hlo hhi heq
  rw [← EReal.coe_add] at heq
  have hlo' : M - δ / 4 < d := EReal.coe_lt_coe_iff.mp hlo
  have hra : M + 3 * δ / 4 < d + ((ω e : ℝ) - (s : ℝ)) := by linarith
  have hfin : detourInfty (PartD.lowerEdge ω e s) q (Qbi.isBigeodesic hq') Pstar.length < ⊤ := by
    rw [heq]
    exact EReal.coe_lt_top _
  have hmax : detourInfty (PartD.lowerEdge ω e s) q (Qbi.isBigeodesic hq') Pstar.length ≤
      detourMax (PartD.lowerEdge ω e s) 0 I Pstar :=
    le_sSup ⟨q, hq', rfl, hfin⟩
  have hraise : ((M + 3 * δ / 4 : ℝ) : EReal) ≤
      detourMax (PartD.lowerEdge ω e s) 0 I Pstar := by
    apply le_trans _ hmax
    rw [heq]
    exact EReal.coe_le_coe_iff.mpr hra.le
  refine ⟨?_, hraise, ?_⟩
  · rw [hE₂]
    refine ⟨hq', ?_, hfin⟩
    rw [heq]
    apply EReal.coe_lt_coe_iff.mpr
    linarith
  · intro hmem
    have horder : ((M + δ / 4 : ℝ) : EReal) ≤ ((M + 3 * δ / 4 : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact (not_lt_of_ge (horder.trans hraise)) hmem.2
end AhlbergHoffman.A2.PartF
