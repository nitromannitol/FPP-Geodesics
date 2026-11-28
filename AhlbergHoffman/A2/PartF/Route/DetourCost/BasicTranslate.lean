/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicNonneg
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxShift

/-!
# Translation of detour costs

Translate competitors and bigeodesics by the same lattice vector.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace DetourCostAux

theorem bigeodesic_translate (ω : Config) (x : Vertex) (q : ℤ → Vertex)
    (hq : IsBigeodesic (latticeShift x ω) q) :
    IsBigeodesic ω (fun i => q i + x) :=
  fun i => PartA.fixed_isRay_shift (hq i)

theorem disjoint_translate (x : Vertex) (q : ℤ → Vertex) (k m r s : ℕ)
    (π : grid.Walk (q (-(r : ℤ))) (q (s : ℤ)))
    (hd : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) k m)) :
    Disjoint {e | e ∈ (π.map (gridTranslate x).toHom).edges}
      (segEdges (fun n : ℕ => q n + x) k m) := by
  rw [Set.disjoint_left] at hd ⊢
  intro e he hseg
  simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨i, hi, him, heq⟩ := hseg
  apply hd he'
  refine ⟨i, hi, him, ?_⟩
  apply Sym2.map.injective (gridTranslate x).injective
  exact heq

theorem cost_translate_le (ω : Config) (x : Vertex) (q : ℤ → Vertex)
    (hq : IsBigeodesic (latticeShift x ω) q) (k m : ℕ) (hm : k < m) :
    detourCost ω (fun i => q i + x) (bigeodesic_translate ω x q hq) k m hm ≤
      detourCost (latticeShift x ω) q hq k m hm := by
  unfold detourCost
  refine le_iInf fun r => le_iInf fun s => le_iInf fun hs =>
    le_iInf fun π => le_iInf fun hp => le_iInf fun hd => ?_
  refine iInf_le_of_le r (iInf_le_of_le s (iInf_le_of_le hs
    (iInf_le_of_le (π.map (gridTranslate x).toHom)
      (iInf_le_of_le (hp.map (gridTranslate x).injective)
        (iInf_le_of_le (disjoint_translate x q k m r s π hd) ?_)))))
  have hw : (walkCost ω (π.map (gridTranslate x).toHom) : ℝ) =
      (walkCost (latticeShift x ω) π : ℝ) :=
    congrArg (fun t : NNReal => (t : ℝ)) (PartA.walkCost_map_configMap (gridTranslate x) ω π)
  have ht : segmentTime ω (fun i => q i + x) (bigeodesic_translate ω x q hq) r s =
      segmentTime (latticeShift x ω) q hq r s := by
    rw [segmentTime_eq_passageTime, segmentTime_eq_passageTime, passageTime_latticeShift]
  exact le_of_eq (congrArg (fun t : ℝ => (t : EReal)) (congrArg₂ (fun a b : ℝ => a - b) hw ht))

theorem cost_translate_eq (ω : Config) (x : Vertex) (q : ℤ → Vertex)
    (hq : IsBigeodesic (latticeShift x ω) q) (k m : ℕ) (hm : k < m) :
    detourCost ω (fun i => q i + x) (bigeodesic_translate ω x q hq) k m hm =
      detourCost (latticeShift x ω) q hq k m hm := by
  apply le_antisymm (cost_translate_le ω x q hq k m hm)
  have hc : latticeShift (-x) (latticeShift x ω) = ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  have hb : IsBigeodesic (latticeShift (-x) (latticeShift x ω)) (fun i => q i + x) := by
    rw [hc]
    exact bigeodesic_translate ω x q hq
  have h := cost_translate_le (latticeShift x ω) (-x) (fun i => q i + x) hb k m hm
  simpa only [hc, add_neg_cancel_right] using h

theorem infty_translate_eq (ω : Config) (x : Vertex) (q : ℤ → Vertex)
    (hq : IsBigeodesic (latticeShift x ω) q) :
    ∀ k, detourInfty ω (fun i => q i + x) (bigeodesic_translate ω x q hq) k =
      detourInfty (latticeShift x ω) q hq k := by
  intro k
  unfold detourInfty
  exact iSup_congr fun m => iSup_congr fun hm => cost_translate_eq ω x q hq k m hm

theorem Qbi_translate (ω : Config) (x y : Vertex) (q : ℤ → Vertex)
    (I : Set Slope) (P : List Vertex) (hq : q ∈ Qbi (latticeShift x ω) y I P) :
    (fun i => q i + x) ∈ Qbi ω (y + x) I (P.map (· + x)) := by
  obtain ⟨hroot, hinj, hbg, hlin, hpre⟩ := hq
  refine ⟨congrArg (· + x) hroot, ?_, bigeodesic_translate ω x q hbg, ?_, ?_⟩
  · intro i j he
    exact hinj (add_right_cancel he)
  · obtain ⟨ρ, hρ, hlin⟩ := hlin
    exact ⟨ρ, hρ, PartA.fixed_busemannLinearTo_shift hlin⟩
  · simpa only [PartD.pathPrefix, List.length_map, List.map_map, Function.comp_def]
      using congrArg (List.map (· + x)) hpre

theorem max_translate_le (ω : Config) (x y : Vertex) (I : Set Slope) (P : List Vertex) :
    detourMax (latticeShift x ω) y I P ≤ detourMax ω (y + x) I (P.map (· + x)) := by
  unfold detourMax
  refine sSup_le fun d hd => ?_
  obtain ⟨q, hq, heq, hfin⟩ := hd
  apply le_sSup
  refine ⟨fun i => q i + x, Qbi_translate ω x y q I P hq, ?_, hfin⟩
  rw [List.length_map, infty_translate_eq]
  exact heq

end DetourCostAux

theorem Route.F403 : Stmt.F403 := by
  intro ω x I P
  apply le_antisymm
  · have h := DetourCostAux.max_translate_le ω x 0 I (P.map (· - x))
    simpa only [zero_add, List.map_map, Function.comp_def, sub_add_cancel, List.map_id'] using h
  · have h := DetourCostAux.max_translate_le (latticeShift x ω) (-x) x I P
    simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero,
      sub_eq_add_neg] using h

end AhlbergHoffman.A2.PartF
