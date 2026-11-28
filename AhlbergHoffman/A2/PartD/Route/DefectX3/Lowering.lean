/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionForcingAux
public import AhlbergHoffman.R418.Rayb.Busemann

/-! # Forcing a low-defect prefix after lowering its final edge (X3 S8) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S8: the lowered canonical tail follows the prescribed first step and uses the lowered edge. -/
theorem update_canonical_through_edge {ω : Config} (hω : IsMetricConfig ω) {e : Edge}
    {s : ℝ≥0} {δ : ℝ} (hgain : δ < (ω e : ℝ) - s)
    (hω' : IsMetricConfig (Function.update ω e s)) {v y w : ℤ × ℤ} {p : grid.Walk v w}
    (hp : IsGeodesic ω p) (hlen : 1 ≤ p.length) (hy : p.getVert 1 = y)
    (hlast : s(p.getVert (p.length - 1), w) = (e : Sym2 (ℤ × ℤ)))
    {z : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω z B)
    (hdef : (passageTime ω v w : ℝ) - B v w < δ)
    {z' : ℕ → ℤ × ℤ} (hz' : z' ∈ rays (Function.update ω e s) v) (hcoal : Coalesce z' z) :
    z' 1 = y ∧ ∃ l, s(z' l, z' (l + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  have hdom := (abs_le.mp (R418.isBusemann_abs_le hB v w)).2
  have hδ : 0 < δ := by linarith only [hdom, hdef]
  have hse : s ≤ ω e := by exact_mod_cast (show (s : ℝ) ≤ ω e by linarith only [hgain, hδ])
  have hmono : ∀ f, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hfe : f = e
    · subst f
      simpa only [Function.update_self] using hse
    · rw [Function.update_of_ne hfe]
  have hpe : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    have hm := PartB.Transfer.edge_mem_of_getVert p (i := p.length - 1) (by omega)
    rwa [Nat.sub_add_cancel hlen, SimpleGraph.Walk.getVert_length, hlast] at hm
  have hpp := Glue.isPath_of_isGeodesic hω.1 hp
  have hpnew := PartB.Transfer.isGeodesic_update_of_mem_edges hse hpp hp hpe
  have hpcost := PartB.Transfer.walkCost_update_eq_of_mem_edges (ω := ω) (s := s) hpp hpe
  have hlim : Tendsto (fun k => (passageTime ω v w : ℝ) + passageTime ω w (z k) -
      passageTime ω v (z k)) atTop (𝓝 ((passageTime ω v w : ℝ) - B v w)) := by
    have heq : (fun k => (passageTime ω v w : ℝ) + passageTime ω w (z k) -
        passageTime ω v (z k)) = (fun k => (passageTime ω v w : ℝ) -
        ((passageTime ω v (z k) : ℝ) - passageTime ω w (z k))) := by
      funext k
      ring
    rw [heq]
    exact tendsto_const_nhds.sub (hB v w)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hdef))
  obtain ⟨i₀, j₀, ht⟩ := hcoal
  let m := K + 1
  let k := j₀ + m
  let n := i₀ + m
  have hnk : z' n = z k := ht m
  have hn : 1 ≤ n := by dsimp only [n, m]; omega
  obtain ⟨q', hq', hqlen, hqget⟩ := R418.Trap.exists_walk_of_ray hz' n
  obtain ⟨q, hq, _⟩ := hω.2.2 w (z k)
  have hqcost : (walkCost (Function.update ω e s) q : ℝ) ≤ walkCost ω q := by
    exact_mod_cast R418.Trap.walkCost_mono hmono q
  have hsmall := hK k (by dsimp only [k, m]; omega)
  have hpcost' : (walkCost ω p : ℝ) = passageTime ω v w := by rw [hp]
  have hqcost' : (walkCost ω q : ℝ) = passageTime ω w (z k) := by rw [hq]
  have hcompetitor : (walkCost (Function.update ω e s) (p.append q) : ℝ) <
      passageTime ω v (z k) := by
    rw [Glue.walkCost_append, NNReal.coe_add]
    linarith only [hpcost, hqcost, hsmall, hgain, hpcost', hqcost']
  have hmin : (walkCost (Function.update ω e s) q' : ℝ) ≤
      walkCost (Function.update ω e s) (p.append q) := by
    rw [hq', hnk]
    exact_mod_cast Glue.passageTime_le _ _
  have hqe : (e : Sym2 (ℤ × ℤ)) ∈ q'.edges := by
    by_contra hav
    rw [PartB.Transfer.walkCost_update_eq_of_not_mem_edges q' hav] at hmin
    have hold : (passageTime ω v (z k) : ℝ) ≤ walkCost ω q' := by
      rw [← hnk]
      exact_mod_cast Glue.passageTime_le ω q'
    linarith only [hmin, hcompetitor, hold]
  have hwq : w ∈ q'.support := by
    rw [← hlast] at hqe
    exact SimpleGraph.Walk.snd_mem_support_of_mem_edges q' hqe
  have hsplit := q'.take_spec hwq
  have htake := (fusion_isGeodesic_of_append (by rwa [hsplit] :
    IsGeodesic (Function.update ω e s)
      ((q'.takeUntil w hwq).append (q'.dropUntil w hwq)))).1
  have hpeq : q'.takeUntil w hwq = p := (hω'.2.2 v w).unique htake hpnew
  have hqfirst : q'.getVert 1 = y := by
    rw [← hsplit, SimpleGraph.Walk.getVert_append', hpeq, ite_eq_left hlen, hy]
  refine ⟨(hqget 1 hn).symm.trans hqfirst, ?_⟩
  obtain ⟨l, hl, hedge⟩ := R418.Trap.exists_getVert_of_mem_edges q' hqe
  refine ⟨l, ?_⟩
  rw [hqget l (by omega), hqget (l + 1) (by omega)] at hedge
  exact hedge

end AhlbergHoffman.A2.PartD
