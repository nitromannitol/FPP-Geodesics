/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionEvents
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.A2.PartB.TransferAux.Edge

/-!
# A finite detour through the two canonical rays

A sufficiently distant first return has both its cones
outside the protected box. Concatenate the two finite ray segments and erase loops.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

/-- A nearest-neighbour ray rooted at zero stays in the box of its elapsed step count. -/
theorem ray_mem_boxK_step {ω : Config} {g : Ray} (hg : g ∈ rays ω 0) (n : ℕ) :
    g n ∈ boxK (n : ℝ) 0 := by
  have hf := R418.abs_frame_fst_sub_le R418.Frame.std hg.2.1 n
  have hs := R418.abs_frame_snd_sub_le R418.Frame.std hg.2.1 n
  simp only [R418.Frame.std, AddEquiv.refl_apply, hg.1, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hf hs
  rw [abs_le] at hf hs
  simp only [mem_boxK, mem_cubeK, sub_zero]
  exact ⟨by exact_mod_cast hf.1, by exact_mod_cast hf.2,
    by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩

/-- Both cones at a sufficiently distant horizontal point avoid the protected box. -/
theorem cones_disjoint_boxK {H : ℝ} (hH : 1 ≤ H) {m : ℕ} {y : Vertex} (hy : y.2 = 0)
    (hfar : ⌈(2 * H + 2 * m) / sJ⌉ + 2 < y.1) :
    Disjoint (Qplus y H ∪ Qminus y H) (boxK (m : ℝ) 0) := by
  rw [Set.disjoint_left]
  intro w hw hb
  have hb' : -(m : ℝ) ≤ w.1 ∧ (w.1 : ℝ) ≤ m ∧
      -(m : ℝ) ≤ w.2 ∧ (w.2 : ℝ) ≤ m := by
    simpa only [mem_boxK, mem_cubeK, sub_zero] using hb
  have hceil := Int.le_ceil ((2 * H + 2 * m) / sJ)
  have hfar' : ((⌈(2 * H + 2 * m) / sJ⌉ : ℤ) : ℝ) + 2 < (y.1 : ℝ) := by
    exact_mod_cast hfar
  have hdist := le_abs_self (-((w.1 : ℝ) - y.1))
  rw [abs_neg] at hdist
  rcases hw with hp | hm
  · change sJ * |(w.1 : ℝ) - y.1| - H ≤ (w.2 : ℝ) - y.2 at hp
    rw [hy, Int.cast_zero, sub_zero] at hp
    norm_num [sJ] at hceil hfar' hp
    linarith only [hceil, hfar', hp, hdist, hb'.2.1, hb'.2.2.2, hH]
  · change sJ * |(w.1 : ℝ) - y.1| - H ≤ -((w.2 : ℝ) - y.2) at hm
    rw [hy, Int.cast_zero, sub_zero] at hm
    norm_num [sJ] at hceil hfar' hm
    linarith only [hceil, hfar', hm, hdist, hb'.2.1, hb'.2.2.1, hH]

theorem walkCost_reverse_eq (ω : Config) {u v : Vertex} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, SimpleGraph.Dart.edge_symm]

/-- A finite geodesic-ray segment, with its endpoints and support stated explicitly. -/
theorem exists_ray_segment {ω : Config} {y w : Vertex} {g : Ray}
    (hg : g ∈ rays ω y) (hw : w ∈ range g) :
    ∃ p : grid.Walk y w, walkCost ω p = passageTime ω y w ∧
      ∀ v ∈ p.support, v ∈ range g := by
  obtain ⟨n, hn⟩ := hw
  let p := (raySegment g hg.2.1 0 n).copy hg.1 (by simpa only [zero_add] using hn)
  refine ⟨p, ?_, ?_⟩
  · dsimp only [p]
    rw [Glue.walkCost_copy]
    have h := hg.2.2 0 n
    change walkCost ω (raySegment g hg.2.1 0 n) = passageTime ω (g 0) (g (0 + n)) at h
    simpa only [hg.1, zero_add, hn] using h
  · intro v hv
    dsimp only [p] at hv
    rw [SimpleGraph.Walk.support_copy, Glue.support_raySegment, List.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact mem_range_self _

/-- Two rays confined away from the protected box provide a detour for every intersection pair. -/
theorem detourCost_le_triExcess {ω : Config} {q : ℤ → Vertex}
    (hq : IsBigeodesic ω q) (hq0 : q 0 = 0) {m : ℕ} (hm : 0 < m)
    {y : Vertex} {gp gm : Ray} (hgp : gp ∈ rays ω y) (hgm : gm ∈ rays ω y)
    (havoid : Disjoint (range gp ∪ range gm) (boxK (m : ℝ) 0))
    {wp wm : Vertex} (hwp : wp ∈ range gp) (hwqp : wp ∈ range (fun n : ℕ => q n))
    (hwm : wm ∈ range gm) (hwqm : wm ∈ range (fun n : ℕ => q (-(n : ℤ)))) :
    detourCost ω q hq 0 m hm ≤ (triExcess ω y wm wp : EReal) := by
  obtain ⟨s, hs⟩ := hwqp
  obtain ⟨r, hr⟩ := hwqm
  dsimp only at hr hs
  have hray : (fun n : ℕ => q n) ∈ rays ω 0 := by
    refine ⟨hq0, ?_⟩
    simpa only [zero_add] using hq 0
  have hms : m ≤ s := by
    by_contra h
    have hb := ray_mem_boxK_step hray s
    have hb' : q (s : ℤ) ∈ boxK (m : ℝ) 0 := by
      have hle : (s : ℝ) ≤ m := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
      simp only [mem_boxK, mem_cubeK, sub_zero] at hb ⊢
      exact ⟨(neg_le_neg hle).trans hb.1, hb.2.1.trans hle,
        (neg_le_neg hle).trans hb.2.2.1, hb.2.2.2.trans hle⟩
    exact Set.disjoint_left.mp havoid (Or.inl hwp) (hs ▸ hb')
  obtain ⟨pp, hpp, hpps⟩ := exists_ray_segment hgp hwp
  obtain ⟨pm, hpm, hpms⟩ := exists_ray_segment hgm hwm
  let W := pm.reverse.append pp
  let π : grid.Walk (q (-(r : ℤ))) (q (s : ℤ)) := W.bypass.copy hr.symm hs.symm
  have hsupport : ∀ v ∈ π.support, v ∈ range gp ∪ range gm := by
    intro v hv
    rw [SimpleGraph.Walk.support_copy] at hv
    have hv' := W.support_bypass_subset_support hv
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hv'
    exact hv'.elim (fun h => Or.inr (hpms v h)) (fun h => Or.inl (hpps v h))
  have hpath : π.IsPath := by
    exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr W.bypass_isPath
  have hdis : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) 0 m) := by
    rw [Set.disjoint_left]
    rintro e he ⟨i, _, hi, rfl⟩
    have hv := hsupport _ (π.fst_mem_support_of_mem_edges he)
    have hb := ray_mem_boxK_step hray i
    have hle : (i : ℝ) ≤ m := by exact_mod_cast hi.le
    apply Set.disjoint_left.mp havoid hv
    simp only [mem_boxK, mem_cubeK, sub_zero] at hb ⊢
    exact ⟨(neg_le_neg hle).trans hb.1, hb.2.1.trans hle,
      (neg_le_neg hle).trans hb.2.2.1, hb.2.2.2.trans hle⟩
  have hcost : (walkCost ω π : ℝ) ≤ (passageTime ω y wm : ℝ) + passageTime ω y wp := by
    dsimp only [π]
    rw [Glue.walkCost_copy]
    have hb := PartB.Transfer.walkCost_bypass_le ω W
    have he : walkCost ω W = passageTime ω y wm + passageTime ω y wp := by
      dsimp only [W]
      rw [Glue.walkCost_append, walkCost_reverse_eq, hpp, hpm]
    rw [he] at hb
    exact_mod_cast hb
  have ht : segmentTime ω q hq r s = (passageTime ω wm wp : ℝ) := by
    rw [DetourCostAux.segmentTime_eq_passageTime, hr, hs]
  unfold detourCost
  apply iInf_le_of_le r
  apply iInf_le_of_le s
  apply iInf_le_of_le hms
  apply iInf_le_of_le π
  apply iInf_le_of_le hpath
  apply iInf_le_of_le hdis
  apply EReal.coe_le_coe_iff.mpr
  rw [ht]
  exact sub_le_sub_right hcost _

end TwoSidedAux
end AhlbergHoffman.A2.PartF
