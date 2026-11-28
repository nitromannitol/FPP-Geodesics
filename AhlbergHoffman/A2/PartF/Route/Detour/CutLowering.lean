/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Detour.CutSegment
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Lowering an edge on an injective bigeodesic -/
@[expose] public section
open Set Filter
open scoped NNReal Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartC.RowVelocity PartD
namespace DetourAux

theorem integer_segment_contains {ω : Config} {q : ℤ → Vertex} (hbi : IsBigeodesic ω q)
    {e : Edge} {i a b : ℤ} (he : s(q i, q (i + 1)) = (e : Sym2 Vertex))
    (hai : a ≤ i) (hib : i < b) :
    (e : Sym2 Vertex) ∈ (segment hbi a b (by omega)).edges := by
  rw [← he, SimpleGraph.Walk.mk_mem_edges_iff_exists]
  refine ⟨(i - a).toNat, ?_, ?_⟩
  · rw [segment_length]; omega
  · rw [segment_getVert hbi a b (by omega) (by omega),
      segment_getVert hbi a b (by omega) (by omega)]
    congr 2 <;> omega

theorem bigeodesic_lowering {ω : Config} {q : ℤ → Vertex} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    {i : ℤ} (he : s(q i, q (i + 1)) = (e : Sym2 Vertex)) :
    IsBigeodesic (lowerEdge ω e s) q := by
  intro a
  have hr : (fun k : ℕ => q (a + k)) ∈ rays (lowerEdge ω e s) (q a) := by
    apply R418.Trap.mem_rays_of_approx
    intro k
    let u := min a i
    let v := max (a + k) (i + 1)
    have huv : u ≤ v := by dsimp [u, v]; omega
    let p := segment hbi u v huv
    have hp : IsGeodesic (lowerEdge ω e s) p :=
      PartB.Transfer.isGeodesic_update_of_mem_edges hs
        (integer_segment_path hbi hinj u v huv) (segment_isGeodesic hbi u v huv)
        (integer_segment_contains hbi he (by dsimp [u]; omega) (by dsimp [v]; omega))
    have hstart : (p.drop (a - u).toNat).getVert 0 = q a := by
      rw [SimpleGraph.Walk.getVert_zero, segment_getVert hbi u v huv (by dsimp [u, v]; omega)]
      congr 1
      dsimp [u]
      omega
    have hstart' : p.getVert (a - u).toNat = q a := by
      simpa only [SimpleGraph.Walk.drop_getVert, Nat.add_zero] using hstart
    refine ⟨q v, ((p.drop (a - u).toNat).copy hstart' rfl), ?_, ?_, ?_⟩
    · exact geodesic_copy _ _ (R418.Trap.isGeodesic_drop hp _)
    · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, p, segment_length]
      dsimp [u, v]
      omega
    · intro l hl
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
      rw [segment_getVert hbi u v huv (by dsimp [u, v]; omega)]
      congr 1
      dsimp [u]
      omega
  exact hr.2

theorem ereal_iInf_add_real {α : Sort*} (f : α → EReal) (c : ℝ) :
    (⨅ i, f i + (c : EReal)) = (⨅ i, f i) + c := by
  apply le_antisymm
  · have hh : (⨅ i, f i + (c : EReal)) - c ≤ ⨅ i, f i :=
      le_iInf fun i => EReal.sub_le_of_le_add (iInf_le (fun i => f i + (c : EReal)) i)
    have hh' := add_le_add hh (le_refl (c : EReal))
    rwa [EReal.sub_add_cancel] at hh'
  · exact le_iInf fun i => add_le_add (iInf_le f i) (le_refl (c : EReal))

theorem segmentTime_lowering {ω : Config} {q : ℤ → Vertex} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) {e : Edge} {s : ℝ≥0}
    (hbi' : IsBigeodesic (lowerEdge ω e s) q) {j r t : ℕ}
    (he : s(q j, q (j + 1)) = (e : Sym2 Vertex)) (hjt : j < t) :
    segmentTime (lowerEdge ω e s) q hbi' r t =
      segmentTime ω q hbi r t - ((ω e : ℝ) - s) := by
  classical
  have hmem : (j : ℤ) ∈ Finset.Ico (-(r : ℤ)) (t : ℤ) := by
    simp only [Finset.mem_Ico]
    omega
  have hsum : ∀ i : ℤ,
      ((lowerEdge ω e s) ⟨s(q i, q (i + 1)), adj_of_isBigeodesic hbi' i⟩ : ℝ) =
      (ω ⟨s(q i, q (i + 1)), adj_of_isBigeodesic hbi i⟩ : ℝ) -
        (if i = (j : ℤ) then ((ω e : ℝ) - s) else 0) := by
    intro i
    by_cases hij : i = (j : ℤ)
    · subst i
      have he' : (⟨s(q j, q ((j : ℤ) + 1)), adj_of_isBigeodesic hbi j⟩ : Edge) = e := by
        apply Subtype.ext
        simpa only [Nat.cast_add, Nat.cast_one] using he
      simp only [fusLow_lowerEdge_eq, he', Function.update_self, ite_true]
      ring
    · have hne : (⟨s(q i, q (i + 1)), adj_of_isBigeodesic hbi i⟩ : Edge) ≠ e := by
        intro hh
        apply hij
        apply integer_edge_injective hinj
        simpa only [Nat.cast_add, Nat.cast_one] using (congrArg Subtype.val hh).trans he.symm
      simp only [fusLow_lowerEdge_eq, Function.update_of_ne hne, ite_eq_right hij, sub_zero]
  unfold segmentTime
  simp_rw [hsum]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hmem, ite_eq_left]

theorem detourCost_lowering {ω : Config} {q : ℤ → Vertex} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) {e : Edge} {s : ℝ≥0}
    (hbi' : IsBigeodesic (lowerEdge ω e s) q) {j k m : ℕ}
    (he : s(q j, q (j + 1)) = (e : Sym2 Vertex)) (hkj : k ≤ j) (hjm : j < m) :
    detourCost (lowerEdge ω e s) q hbi' k m (by omega) =
      detourCost ω q hbi k m (by omega) + (((ω e : ℝ) - s : ℝ) : EReal) := by
  classical
  have hcost (r t : ℕ) (ht : m ≤ t) (π : grid.Walk (q (-(r : ℤ))) (q (t : ℤ)))
      (hd : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) k m)) :
      (((walkCost (lowerEdge ω e s) π : ℝ) - segmentTime (lowerEdge ω e s) q hbi' r t : ℝ) : EReal) =
      (((walkCost ω π : ℝ) - segmentTime ω q hbi r t : ℝ) : EReal) +
        (((ω e : ℝ) - s : ℝ) : EReal) := by
    have hnot : (e : Sym2 Vertex) ∉ π.edges := by
      intro hmem
      exact Set.disjoint_left.mp hd hmem ⟨j, hkj, hjm, he.symm⟩
    have hw : walkCost (lowerEdge ω e s) π = walkCost ω π :=
      PartB.Transfer.walkCost_update_eq_of_not_mem_edges π hnot
    rw [hw]
    rw [segmentTime_lowering hbi hinj hbi' he (hjm.trans_le ht), ← EReal.coe_add]
    congr 1
    ring
  unfold detourCost
  calc
    _ = ⨅ (r : ℕ) (t : ℕ) (_ : m ≤ t) (π : grid.Walk (q (-(r : ℤ))) (q (t : ℤ)))
        (_ : π.IsPath) (_ : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) k m)),
        (((walkCost ω π : ℝ) - segmentTime ω q hbi r t : ℝ) : EReal) +
          (((ω e : ℝ) - s : ℝ) : EReal) := by
      apply iInf_congr
      intro r
      apply iInf_congr
      intro t
      apply iInf_congr
      intro ht
      apply iInf_congr
      intro π
      apply iInf_congr
      intro hp
      apply iInf_congr
      intro hd
      exact hcost r t ht π hd
    _ = _ := by simp only [ereal_iInf_add_real]

end DetourAux

theorem Route.F416 (hF402 : Stmt.F402) : Stmt.F416 := by
  intro I Pstar ω e s hs q hq j hj hje
  have hbi := Qbi.isBigeodesic hq
  have hinj := Qbi.injective hq
  have hbi' : IsBigeodesic (lowerEdge ω e s) q :=
    DetourAux.bigeodesic_lowering hbi hinj hs.le (by
      simpa only [Nat.cast_add, Nat.cast_one] using hje)
  have hr : (fun n : ℕ => q n) ∈ rays ω 0 := ⟨Qbi.zero hq, by simpa using hbi 0⟩
  have hr' : (fun n : ℕ => q n) ∈ rays (lowerEdge ω e s) 0 :=
    ⟨Qbi.zero hq, by simpa using hbi' 0⟩
  have hq' : q ∈ Qbi (lowerEdge ω e s) 0 I Pstar := by
    refine ⟨hq.1, hinj, hbi', ?_, hq.2.2.2.2⟩
    obtain ⟨ρ, hρ, hlin⟩ := hq.2.2.2.1
    exact ⟨ρ, hρ, busemannLinearTo_lowerEdge_proof hs.le hr' hlin⟩
  refine ⟨hq', ?_⟩
  have hold := (hF402 ω q hbi Pstar.length).2
  have hnew := (hF402 (lowerEdge ω e s) q hbi' Pstar.length).2
  have hadd : Tendsto (fun n : ℕ => detourCost ω q hbi Pstar.length
      (Pstar.length + 1 + n) (by omega) + (((ω e : ℝ) - s : ℝ) : EReal)) atTop
      (𝓝 (detourInfty ω q hbi Pstar.length + (((ω e : ℝ) - s : ℝ) : EReal))) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _))).tendsto.comp (hold.prodMk_nhds tendsto_const_nhds)
  have hevent : (fun n : ℕ => detourCost (lowerEdge ω e s) q hbi' Pstar.length
      (Pstar.length + 1 + n) (by omega)) =ᶠ[atTop]
      (fun n : ℕ => detourCost ω q hbi Pstar.length
      (Pstar.length + 1 + n) (by omega) + (((ω e : ℝ) - s : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop j] with n hn
    exact DetourAux.detourCost_lowering hbi hinj hbi' hje hj (by omega)
  exact tendsto_nhds_unique hnew (hadd.congr' hevent.symm)

end AhlbergHoffman.A2.PartF
