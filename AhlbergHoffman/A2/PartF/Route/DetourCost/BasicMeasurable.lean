/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicNonneg

/-!
# Joint measurability of detour costs

Replace the geodesic segment cost by passage time, and index all
competitors by fixed endpoints and walks. Invalid competitors have value top.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace DetourCostAux

private instance countableWalk (a b : Vertex) : Countable (grid.Walk a b) :=
  SimpleGraph.Walk.support_injective.countable

open scoped Classical in
noncomputable def costOnPairs (p : Config × (ℤ → Vertex)) (k m : ℕ) : EReal :=
  ⨅ (r : ℕ) (s : ℕ) (_ : m ≤ s) (a : Vertex) (b : Vertex) (π : grid.Walk a b) (_ : π.IsPath),
    if p.2 (-(r : ℤ)) = a ∧ p.2 (s : ℤ) = b ∧
        Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => p.2 n) k m) then
      (((walkCost p.1 π : ℝ) - (passageTime p.1 a b : ℝ) : ℝ) : EReal)
    else ⊤

theorem costOnPairs_eq (ω : Config) (q : ℤ → Vertex) (hq : IsBigeodesic ω q)
    (k m : ℕ) (hm : k < m) : costOnPairs (ω, q) k m = detourCost ω q hq k m hm := by
  classical
  unfold costOnPairs detourCost
  apply le_antisymm
  · refine le_iInf fun r => le_iInf fun s => le_iInf fun hs =>
      le_iInf fun π => le_iInf fun hp => le_iInf fun hd => ?_
    refine iInf_le_of_le r (iInf_le_of_le s (iInf_le_of_le hs
      (iInf_le_of_le (q (-(r : ℤ))) (iInf_le_of_le (q (s : ℤ))
        (iInf_le_of_le π (iInf_le_of_le hp ?_))))))
    rw [ite_eq_left (by exact ⟨rfl, rfl, hd⟩), segmentTime_eq_passageTime]
  · refine le_iInf fun r => le_iInf fun s => le_iInf fun hs =>
      le_iInf fun a => le_iInf fun b => le_iInf fun π => le_iInf fun hp => ?_
    split_ifs with h
    · obtain ⟨ha, hb, hd⟩ := h
      subst a b
      rw [← segmentTime_eq_passageTime ω q hq r s]
      exact iInf_le_of_le r (iInf_le_of_le s (iInf_le_of_le hs
        (iInf_le_of_le π (iInf_le_of_le hp (iInf_le_of_le hd le_rfl)))))
    · exact le_top

theorem measurableSet_avoids (k m : ℕ) (a b : Vertex) (π : grid.Walk a b) :
    MeasurableSet {p : Config × (ℤ → Vertex) |
      Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => p.2 n) k m)} := by
  have he : {p : Config × (ℤ → Vertex) |
      Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => p.2 n) k m)} =
      ⋂ i : ℕ, {p | k ≤ i → i < m → s(p.2 (i : ℤ), p.2 ((i : ℤ) + 1)) ∉ π.edges} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.disjoint_left, segEdges]
    constructor
    · intro h i hi him he
      exact h he ⟨i, hi, him, by simp only [Nat.cast_add, Nat.cast_one]⟩
    · intro h e he ⟨i, hi, him, heq⟩
      subst e
      exact h i hi him (by simpa only [Nat.cast_add, Nat.cast_one] using he)
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Measurable (fun p : Config × (ℤ → Vertex) =>
      (p.2 (i : ℤ), p.2 ((i : ℤ) + 1))) :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  exact hc (MeasurableSet.of_discrete : MeasurableSet
    {v : Vertex × Vertex | k ≤ i → i < m → s(v.1, v.2) ∉ π.edges})

theorem measurable_costOnPairs (k m : ℕ) : Measurable (fun p => costOnPairs p k m) := by
  classical
  unfold costOnPairs
  refine Measurable.iInf fun r => Measurable.iInf fun s => Measurable.iInf fun _ =>
    Measurable.iInf fun a => Measurable.iInf fun b => Measurable.iInf fun π =>
      Measurable.iInf fun _ => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const).inter
      ((measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const).inter
        (measurableSet_avoids k m a b π))
  · exact (((Shape.measurable_walkCost π).coe_nnreal_real.comp measurable_fst).sub
      ((Shape.measurable_passageTime a b).coe_nnreal_real.comp measurable_fst)).coe_real_ereal

end DetourCostAux

theorem Route.F404 : Stmt.F404 := by
  intro x k
  have hc (m : ℕ) (hm : k < m) :
      Measurable (fun p : {p : Config × (ℤ → Vertex) //
        p.2 0 = x ∧ Function.Injective p.2 ∧ IsBigeodesic p.1 p.2} =>
        detourCost p.1.1 p.1.2 p.2.2.2 k m hm) := by
    have h : Measurable (fun p : {p : Config × (ℤ → Vertex) //
        p.2 0 = x ∧ Function.Injective p.2 ∧ IsBigeodesic p.1 p.2} =>
        DetourCostAux.costOnPairs p.1 k m) :=
      (DetourCostAux.measurable_costOnPairs k m).comp measurable_subtype_coe
    convert h using 1
    funext p
    exact (DetourCostAux.costOnPairs_eq p.1.1 p.1.2 p.2.2.2 k m hm).symm
  refine ⟨hc, ?_⟩
  exact Measurable.iSup fun m => Measurable.iSup fun hm => hc m hm

end AhlbergHoffman.A2.PartF
