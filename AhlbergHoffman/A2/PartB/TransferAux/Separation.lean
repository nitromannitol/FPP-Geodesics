/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Extremum
public import AhlbergHoffman.A2.PartB.TransferAux.Length
public import AhlbergHoffman.A2.PartB.TransferAux.Limits
public import AhlbergHoffman.A2.PartC.WedgeAux.Stem

/-!
# The separating curve after lowering an edge

Step of the one-sided root transfer. The curve of the two recomputed tails misses
the fixed old path from `v` to `x`, placing `x` in its exterior component.
A prefix limit to the recomputed ray either coalesces with it or remains
in that exterior component. These are component statements; converting
them into a circular end-order inequality is a separate step.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem passageTime_update_le {ω : Config} {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    (x z : ℤ × ℤ) : passageTime (Function.update ω e s) x z ≤ passageTime ω x z := by
  apply R418.Trap.passageTime_mono
  intro f
  by_cases hf : f = e
  · subst f
    simpa only [Function.update_self] using hs
  · rw [Function.update_of_ne hf]

theorem passageTime_to_edge_start_update {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e) {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (hh : h ∈ rays ω v) {i : ℕ}
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ))) :
    passageTime (Function.update ω e s) v (h i) = passageTime ω v (h i) := by
  obtain ⟨p, hp, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hh (i + 1)
  have hpe : s(p.getVert i, p.getVert (i + 1)) = (e : Sym2 (ℤ × ℤ)) := by
    rw [hagree i (by omega), hagree (i + 1) le_rfl, he]
  have hpp := Glue.isPath_of_isGeodesic hω.1 hp
  have hmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    rw [← hpe]
    exact edge_mem_of_getVert p (by omega)
  have hp' := isGeodesic_update_of_mem_edges hs hpp hp hmem
  have havoid := (not_mem_edges_take_drop hpp (by omega) hpe).1
  have hcost := walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) (p.take i) havoid
  rw [R418.Trap.isGeodesic_take hp' i, R418.Trap.isGeodesic_take hp i,
    hagree i (by omega)] at hcost
  exact hcost

theorem curve_avoids_old_geo {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    (hω' : IsMetricConfig (Function.update ω e s)) {v x : ℤ × ℤ}
    {h a : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) (ha : a ∈ rays (Function.update ω e s) v)
    {i : ℕ} (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hah : AgreeUpTo a h (i + 1)) (hne : a ≠ h)
    (hcut : ∀ z ∈ geoSet ω v x, passageTime ω v z < passageTime ω v (h i)) :
    ∀ z ∈ geoSet ω v x, toPlane z ∉
      wedgeCurve a h hω' ha (mem_rays_update_of_edge hω hs hh he) hne := by
  have hh' := mem_rays_update_of_edge hω hs hh he
  have htime := passageTime_to_edge_start_update hω hs hh he
  have hlower : ∀ (b : ℕ → ℤ × ℤ), b ∈ rays (Function.update ω e s) v → b i = h i →
      ∀ k ≥ i, (passageTime ω v (h i) : ℝ) ≤ passageTime (Function.update ω e s) v (b k) := by
    intro b hb hbi k hki
    have hadd := passageTime_ray_add hb hki
    rw [hbi, htime] at hadd
    have hnonneg : (0 : ℝ) ≤ passageTime (Function.update ω e s) (h i) (b k) :=
      NNReal.coe_nonneg _
    linarith only [hadd, hnonneg]
  intro z hz hcurve
  obtain ⟨k, hk, haz | hhz⟩ := (toPlane_mem_wedgeCurve_iff hω' ha hh' hne).1 hcurve
  · have hki := PartC.le_curve_index_of_agree hah hk
    have hge := hlower a ha (hah i (by omega)) k (by omega)
    rw [haz] at hge
    have hle : (passageTime (Function.update ω e s) v z : ℝ) ≤ passageTime ω v z := by
      exact_mod_cast passageTime_update_le hs v z
    have hlt : (passageTime ω v z : ℝ) < passageTime ω v (h i) := by exact_mod_cast hcut z hz
    linarith only [hge, hle, hlt]
  · have hki := PartC.le_curve_index_of_agree hah hk
    have hge := hlower h hh' rfl k (by omega)
    rw [hhz] at hge
    have hle : (passageTime (Function.update ω e s) v z : ℝ) ≤ passageTime ω v z := by
      exact_mod_cast passageTime_update_le hs v z
    have hlt : (passageTime ω v z : ℝ) < passageTime ω v (h i) := by exact_mod_cast hcut z hz
    linarith only [hge, hle, hlt]

theorem equal_tails_of_coalesce_of_meet {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {q h : ℕ → ℤ × ℤ} (hq : q ∈ rays ω x) (hh : h ∈ rays ω v)
    (hcoal : Coalesce q h) {l i : ℕ} (hmeet : q l = h i) :
    ∀ n, q (l + n) = h (i + n) := by
  have hq' := R418.Trap.mem_rays_suffix hq l
  rw [hmeet] at hq'
  have hh' := R418.Trap.mem_rays_suffix hh i
  have hc : Coalesce (fun n => q (l + n)) (fun n => h (i + n)) := by
    obtain ⟨a, b, hab⟩ := hcoal
    refine ⟨a + i, b + l, fun n => ?_⟩
    change q (l + (a + i + n)) = h (i + (b + l + n))
    rw [show l + (a + i + n) = a + (l + i + n) by omega,
      show i + (b + l + n) = b + (l + i + n) by omega]
    exact hab (l + i + n)
  have heq := eq_of_coalesce_of_mem_rays hω hq' hh' hc
  exact fun n => congrFun heq n

end AhlbergHoffman.A2.PartB.Transfer
