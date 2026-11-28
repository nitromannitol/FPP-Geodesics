/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.RayForce

/-!
# Stabilization after forcing geodesics through a vertex of a ray

Step of the one-sided root transfer. Unique finite geodesics identify a fixed prefix
to the forced vertex and the target ray's forward suffix. This yields full
prefix convergence, rather than just a subsequential limit.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem stabilizes_of_through_ray_vertex {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) (i : ℕ)
    (hthrough : ∀ J ≥ i, ∀ p : grid.Walk x (h J), IsGeodesic ω p → h i ∈ p.support) :
    ∃ q ∈ rays ω x, Coalesce q h ∧
      ∀ m, ∀ᶠ J in atTop, ∀ p : grid.Walk x (h J), IsGeodesic ω p →
        m < p.length ∧ ∀ k ≤ m, p.getVert k = q k := by
  obtain ⟨p₀, hp₀, -⟩ := hω.2.2 x (h i)
  let q : ℕ → ℤ × ℤ := fun n =>
    if n ≤ p₀.length then p₀.getVert n else h (i + (n - p₀.length))
  have hagree : ∀ J ≥ i, ∀ p : grid.Walk x (h J), IsGeodesic ω p →
      p.length = p₀.length + (J - i) ∧ ∀ k ≤ p.length, p.getVert k = q k := by
    intro J hJ p hp
    obtain ⟨l, hw, hl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hthrough J hJ p hp)
    have hindex : l = p₀.length := R418.Trap.index_eq_length hω.2.2 hp hp₀ hl hw
    let a : grid.Walk x (h i) := (p.take l).copy rfl hw
    have ha : IsGeodesic ω a := by
      change walkCost ω ((p.take l).copy rfl hw) = _
      rw [Glue.walkCost_copy, R418.Trap.isGeodesic_take hp l, hw]
    have hae : a = p₀ := (hω.2.2 x (h i)).unique ha hp₀
    let b : grid.Walk (h i) (h J) := (p.drop l).copy hw rfl
    have hb : IsGeodesic ω b := by
      change walkCost ω ((p.drop l).copy hw rfl) = _
      rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop hp l, hw]
    have hend : b.getVert b.length = (fun n => h (i + n)) (J - i) := by
      rw [SimpleGraph.Walk.getVert_length]
      congr 1
      omega
    obtain ⟨hblen, hbagree⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hb
      (R418.Trap.mem_rays_suffix hh i) le_rfl hend
    have hlen : p.length = p₀.length + (J - i) := by
      dsimp only [b] at hblen
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] at hblen
      omega
    refine ⟨hlen, fun k hk => ?_⟩
    dsimp only [q]
    split_ifs with hk₀
    · have hv := congrArg (fun c : grid.Walk x (h i) => c.getVert k) hae
      dsimp only [a] at hv
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        min_eq_right (by omega : k ≤ l)] at hv
      exact hv
    · have hkb : k - l ≤ b.length := by
        dsimp only [b]
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
        omega
      have hv := hbagree (k - l) hkb
      dsimp only [b] at hv
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
        Nat.add_sub_of_le (by omega : l ≤ k)] at hv
      simpa only [hindex] using hv
  have hconv : ∀ m, ∀ᶠ J in atTop, ∀ p : grid.Walk x (h J), IsGeodesic ω p →
      m < p.length ∧ ∀ k ≤ m, p.getVert k = q k := by
    intro m
    filter_upwards [eventually_ge_atTop (i + m + 1)] with J hJ
    intro p hp
    obtain ⟨hlen, hpq⟩ := hagree J (by omega) p hp
    exact ⟨by omega, fun k hk => hpq k (by omega)⟩
  have hq : q ∈ rays ω x := by
    apply R418.Trap.mem_rays_of_approx
    intro m
    obtain ⟨J, hJ⟩ := (hconv m).exists
    obtain ⟨p, hp, -⟩ := hω.2.2 x (h J)
    obtain ⟨hlen, hpq⟩ := hJ p hp
    exact ⟨h J, p, hp, hlen.le, hpq⟩
  refine ⟨q, hq, ⟨p₀.length, i, fun n => ?_⟩, hconv⟩
  dsimp only [q]
  split_ifs with hn
  · have hn0 : n = 0 := by omega
    subst n
    simp only [Nat.add_zero, SimpleGraph.Walk.getVert_length]
  · congr 1
    omega

theorem eventually_forward_and_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} {t δ : ℝ} (hδ : 0 < δ)
    (hheavy : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ)
    (hω' : IsMetricConfig (Function.update ω e s))
    {v x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    {N i : ℕ} (hNi : N ≤ i) (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hcut : ∀ z ∈ geoSet ω x (h N), passageTime ω v z < passageTime ω v (h i))
    (hex : ∀ J ≥ N, (passageTime ω x (h N) : ℝ) + passageTime ω (h N) (h J) -
      passageTime ω x (h J) < δ / 2) :
    ∃ q ∈ rays (Function.update ω e s) x, Coalesce q h ∧
      (∃ l, q l = h i ∧ q (l + 1) = h (i + 1)) ∧
      ∀ m, ∀ᶠ J in atTop, ∀ p : grid.Walk x (h J),
        IsGeodesic (Function.update ω e s) p → m < p.length ∧
          ∀ k ≤ m, p.getVert k = q k := by
  have hsle : s ≤ ω e := by exact_mod_cast (by linarith only [hs, hheavy, hδ] : (s : ℝ) ≤ ω e)
  have hh' := mem_rays_update_of_edge hω hsle hh he
  have hforward : ∀ J > i, ∀ p : grid.Walk x (h J), IsGeodesic (Function.update ω e s) p →
      ∃ l < p.length, p.getVert l = h i ∧ p.getVert (l + 1) = h (i + 1) := by
    intro J hJ p hp
    exact forward_of_mem_edges_update_to_ray hω hsle hh hJ he
      (Glue.isPath_of_isGeodesic hω'.1 hp) hp
      (mem_edges_update_to_ray hω hδ hheavy hs hh hNi hJ he hcut (hex J (by omega)) hp)
  obtain ⟨q, hq, hcoal, hconv⟩ := stabilizes_of_through_ray_vertex hω' hh' (i + 1) (by
    intro J hJ p hp
    obtain ⟨l, hl, -, hw⟩ := hforward J (by omega) p hp
    exact SimpleGraph.Walk.mem_support_iff_exists_getVert.2 ⟨l + 1, hw, hl⟩)
  obtain ⟨p, hp, -⟩ := hω'.2.2 x (h (i + 1))
  obtain ⟨l, hl, h1, h2⟩ := hforward (i + 1) (by omega) p hp
  have hthrough : ∃ j, q j = h (i + 1) := by
    obtain ⟨J, hJ, hlarge⟩ := ((hconv (p.length + 1)).and
      (eventually_ge_atTop (i + 1))).exists
    obtain ⟨r, hr, -⟩ := hω'.2.2 x (h J)
    obtain ⟨lr, hlr, -, hwr⟩ := hforward J (by omega) r hr
    have hindex : lr + 1 = p.length := R418.Trap.index_eq_length hω'.2.2 hr hp hlr hwr
    exact ⟨p.length, ((hJ r hr).2 p.length (by omega)).symm.trans (hindex ▸ hwr)⟩
  obtain ⟨j, hj⟩ := hthrough
  obtain ⟨-, hqp⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω'.2.2 hp hq le_rfl
    ((SimpleGraph.Walk.getVert_length p).trans hj.symm)
  refine ⟨q, hq, hcoal, ⟨l, ?_, ?_⟩, hconv⟩
  · exact (hqp l hl.le).symm.trans h1
  · exact (hqp (l + 1) hl).symm.trans h2

end AhlbergHoffman.A2.PartB.Transfer
