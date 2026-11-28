/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.DetourCost

/-!
# Order properties of detour costs

Range, monotonicity and convergence to the supremum.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace DetourCostAux

theorem cost_mono (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q)
    (k m m' : ℕ) (hm : k < m) (hmm' : m ≤ m') :
    detourCost ω q hq k m hm ≤ detourCost ω q hq k m' (hm.trans_le hmm') := by
  unfold detourCost
  refine le_iInf fun r => le_iInf fun s => le_iInf fun hs =>
    le_iInf fun π => le_iInf fun hp => le_iInf fun hd => ?_
  exact iInf_le_of_le r (iInf_le_of_le s (iInf_le_of_le (hmm'.trans hs)
    (iInf_le_of_le π (iInf_le_of_le hp
      (iInf_le_of_le (hd.mono_right (segEdges_mono hmm')) le_rfl)))))

end DetourCostAux

theorem Route.F401 (hF400 : Stmt.F400) : Stmt.F401 := by
  intro ω
  have hn (q : ℤ → Vertex) (hq : IsBigeodesic ω q) (k : ℕ) :
      0 ≤ detourInfty ω q hq k :=
    (hF400 ω q hq k (k + 1) (by omega)).trans (detourCost_le_detourInfty (by omega))
  refine ⟨hn, fun x I P => ?_⟩
  classical
  unfold detourMax
  by_cases he : {d : EReal | ∃ (q : ℤ → Vertex) (hq : q ∈ Qbi ω x I P),
    d = detourInfty ω q (Qbi.isBigeodesic hq) P.length ∧ d < ⊤} = ∅
  · exact Or.inl (by rw [he, sSup_empty])
  · obtain ⟨d, q, hq, rfl, hd⟩ := Set.nonempty_iff_ne_empty.mpr he
    exact Or.inr ((hn q (Qbi.isBigeodesic hq) P.length).trans
      (le_sSup ⟨q, hq, rfl, hd⟩))

theorem Route.F402 : Stmt.F402 := by
  intro ω q hq k
  refine ⟨DetourCostAux.cost_mono ω q hq k, ?_⟩
  have he : detourInfty ω q hq k =
      ⨆ n : ℕ, detourCost ω q hq k (k + 1 + n) (by omega) := by
    apply le_antisymm
    · refine iSup_le fun m => iSup_le fun hm => ?_
      have h : k + 1 + (m - (k + 1)) = m := by omega
      exact le_iSup_of_le (m - (k + 1)) (by simp only [h]; exact le_rfl)
    · exact iSup_le fun n => detourCost_le_detourInfty (by omega)
  rw [he]
  exact tendsto_atTop_iSup fun n n' h =>
    DetourCostAux.cost_mono ω q hq k _ _ (by omega) (by omega)

end AhlbergHoffman.A2.PartF
