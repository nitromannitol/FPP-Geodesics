/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionForcingAux
public import AhlbergHoffman.R418.Rayb.Busemann

/-! # Pathwise forcing after lowering a heavy edge of a low-defect ray -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- Two geodesic walks from the same vertex to equal endpoints agree vertex by vertex, on a metric
configuration. -/
private theorem defmap_geodesic_unique {ω : Config} (hω : IsMetricConfig ω) {u z z' : ℤ × ℤ}
    (r : grid.Walk u z) (q : grid.Walk u z') (hz : z = z') (hr : IsGeodesic ω r)
    (hq : IsGeodesic ω q) : r.length = q.length ∧ ∀ i, r.getVert i = q.getVert i := by
  subst hz
  have := (hω.2.2 u z).unique hr hq
  subst this
  exact ⟨rfl, fun _ => rfl⟩

/-- **Forcing after lowering a heavy edge.** -/
theorem lowering_forces_prefix_and_edge_proof {ω : Config} (hω : IsMetricConfig ω) {G0 : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω G0 B) {v' : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω v' P) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ j, defect ω B v' g j ≤ δ / 2) {a : ℕ}
    (ha : P.length ≤ a) {e : Edge} (he : (e : Sym2 (ℤ × ℤ)) = s(g a, g (a + 1))) {c : ℝ≥0}
    (hc : (c : ℝ) + δ < ω e) {g'' : ℕ → ℤ × ℤ} (hg'' : g'' ∈ rays (Function.update ω e c) v')
    (hco : Coalesce g'' G0) :
    g'' ∈ cyl (Function.update ω e c) v' P ∧ ∃ k, g'' k = g a ∧ g'' (k + 1) = g (a + 1) := by
  classical
  have hgain : δ < (ω e : ℝ) - c := by linarith only [hc]
  have hse : c ≤ ω e := by exact_mod_cast (show (c : ℝ) ≤ ω e by linarith only [hgain, hδ])
  have hmono : ∀ f, Function.update ω e c f ≤ ω f := by
    intro f
    by_cases hfe : f = e
    · subst f
      simpa only [Function.update_self] using hse
    · rw [Function.update_of_ne hfe]
  -- the prefix of `g` through the edge
  obtain ⟨p, hp, hplen, hpget⟩ := R418.Trap.exists_walk_of_ray hg.1 (a + 1)
  have hpe : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    have hm := PartB.Transfer.edge_mem_of_getVert p (i := a) (by omega)
    rwa [hpget a (by omega), hpget (a + 1) le_rfl, ← he] at hm
  have hpp := Glue.isPath_of_isGeodesic hω.1 hp
  have hpnew := PartB.Transfer.isGeodesic_update_of_mem_edges hse hpp hp hpe
  have hpcost := PartB.Transfer.walkCost_update_eq_of_mem_edges (ω := ω) (s := c) hpp hpe
  have hdef : (passageTime ω v' (g (a + 1)) : ℝ) - B v' (g (a + 1)) < δ :=
    lt_of_le_of_lt (hd (a + 1)) (by linarith only [hδ])
  have hlim : Tendsto (fun k => (passageTime ω v' (g (a + 1)) : ℝ) +
      passageTime ω (g (a + 1)) (G0 k) - passageTime ω v' (G0 k)) atTop
      (𝓝 ((passageTime ω v' (g (a + 1)) : ℝ) - B v' (g (a + 1)))) := by
    have heq : (fun k => (passageTime ω v' (g (a + 1)) : ℝ) + passageTime ω (g (a + 1)) (G0 k) -
        passageTime ω v' (G0 k)) = (fun k => (passageTime ω v' (g (a + 1)) : ℝ) -
        ((passageTime ω v' (G0 k) : ℝ) - passageTime ω (g (a + 1)) (G0 k))) := by
      funext k
      ring
    rw [heq]
    exact tendsto_const_nhds.sub (hB v' (g (a + 1)))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hdef))
  obtain ⟨i₀, j₀, ht⟩ := hco
  let m := K + 1
  let k := j₀ + m
  let n := i₀ + m
  have hnk : g'' n = G0 k := ht m
  obtain ⟨q', hq'geo, hq'len, hqget⟩ := R418.Trap.exists_walk_of_ray hg'' n
  obtain ⟨q, hq, _⟩ := hω.2.2 (g (a + 1)) (G0 k)
  have hqcost : (walkCost (Function.update ω e c) q : ℝ) ≤ walkCost ω q := by
    exact_mod_cast R418.Trap.walkCost_mono hmono q
  have hsmall := hK k (by dsimp only [k, m]; omega)
  have hpcost' : (walkCost ω p : ℝ) = passageTime ω v' (g (a + 1)) := by rw [hp]
  have hqcost' : (walkCost ω q : ℝ) = passageTime ω (g (a + 1)) (G0 k) := by rw [hq]
  have hcompetitor : (walkCost (Function.update ω e c) (p.append q) : ℝ) <
      passageTime ω v' (G0 k) := by
    rw [Glue.walkCost_append, NNReal.coe_add]
    linarith only [hpcost, hqcost, hsmall, hgain, hpcost', hqcost']
  have hmin : (walkCost (Function.update ω e c) q' : ℝ) ≤
      walkCost (Function.update ω e c) (p.append q) := by
    have h1 : walkCost (Function.update ω e c) q' = passageTime (Function.update ω e c) v' (g'' n) :=
      hq'geo
    rw [h1, hnk]
    exact_mod_cast Glue.passageTime_le _ _
  have hqe : (e : Sym2 (ℤ × ℤ)) ∈ q'.edges := by
    by_contra hav
    rw [PartB.Transfer.walkCost_update_eq_of_not_mem_edges q' hav] at hmin
    have hold : (passageTime ω v' (G0 k) : ℝ) ≤ walkCost ω q' := by
      rw [← hnk]
      exact_mod_cast Glue.passageTime_le ω q'
    linarith only [hmin, hcompetitor, hold]
  -- the first index at which `g''` traverses the edge
  have hex : ∃ l, s(g'' l, g'' (l + 1)) = (e : Sym2 (ℤ × ℤ)) := by
    obtain ⟨l, hl, hedge⟩ := R418.Trap.exists_getVert_of_mem_edges q' hqe
    refine ⟨l, ?_⟩
    rw [hqget l (by omega), hqget (l + 1) (by omega)] at hedge
    exact hedge
  let l₀ := Nat.find hex
  have hl₀ : s(g'' l₀, g'' (l₀ + 1)) = (e : Sym2 (ℤ × ℤ)) := Nat.find_spec hex
  have hl₀min : ∀ i < l₀, s(g'' i, g'' (i + 1)) ≠ (e : Sym2 (ℤ × ℤ)) :=
    fun i hi => Nat.find_min hex hi
  obtain ⟨r, hrgeo, hrlen, hrget⟩ := R418.Trap.exists_walk_of_ray hg'' l₀
  have hre : (e : Sym2 (ℤ × ℤ)) ∉ r.edges := by
    intro hmem
    obtain ⟨t, ht', hedge⟩ := R418.Trap.exists_getVert_of_mem_edges r hmem
    rw [hrlen] at ht'
    rw [hrget t ht'.le, hrget (t + 1) ht'] at hedge
    exact hl₀min t ht' hedge
  have hrcost := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := c) r hre
  obtain ⟨q₂, hq₂, _⟩ := hω.2.2 v' (g'' l₀)
  have hT' : passageTime (Function.update ω e c) v' (g'' l₀) ≤ passageTime ω v' (g'' l₀) := by
    have h1 : walkCost (Function.update ω e c) q₂ ≤ walkCost ω q₂ := R418.Trap.walkCost_mono hmono q₂
    calc passageTime (Function.update ω e c) v' (g'' l₀) ≤ walkCost (Function.update ω e c) q₂ :=
          Glue.passageTime_le _ _
      _ ≤ walkCost ω q₂ := h1
      _ = passageTime ω v' (g'' l₀) := hq₂
  have hrgeoω : IsGeodesic ω r := by
    apply le_antisymm _ (Glue.passageTime_le ω r)
    have h1 : walkCost (Function.update ω e c) r = passageTime (Function.update ω e c) v' (g'' l₀) :=
      hrgeo
    rw [← hrcost, h1]
    exact hT'
  obtain ⟨pa, hpa, hpalen, hpaget⟩ := R418.Trap.exists_walk_of_ray hg.1 a
  rcases Sym2.eq_iff.mp (hl₀.trans he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hlen, hv⟩ := defmap_geodesic_unique hω r pa h1 hrgeoω hpa
    have hla : l₀ = a := by omega
    have hagree : ∀ i ≤ a, g'' i = g i := by
      intro i hi
      rw [← hrget i (by omega), hv i, hpaget i hi]
    refine ⟨⟨hg'', fun i hi => ?_⟩, a, hagree a le_rfl, ?_⟩
    · rw [hagree (i + 1) (by omega)]
      exact hg.2 i hi
    · rw [← hla] at h2 ⊢
      rw [h2]
  · exfalso
    obtain ⟨hlen, hv⟩ := defmap_geodesic_unique hω r p h1 hrgeoω hp
    have hla : l₀ = a + 1 := by omega
    have h3 : s(g'' a, g'' (a + 1)) = (e : Sym2 (ℤ × ℤ)) := by
      rw [← hrget a (by omega), ← hrget (a + 1) (by omega), hv a, hv (a + 1), hpget a (by omega),
        hpget (a + 1) le_rfl, he]
    exact hl₀min a (by omega) h3

end AhlbergHoffman.A2.PartD
