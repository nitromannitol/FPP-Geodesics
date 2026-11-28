/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxMetric
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxPlanar
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxTails

/-! # Stabilization of restricted paths to a common canonical tail -/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_eventually_minimizers_meet_merger
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    {b i j : ℤ} (hib : i < b) (hbj : b < j)
    (L U g : ℕ → fixedHalfPlane n a)
    (hL : fixedRestrictedRay ω (fixedHalfPlane n a) L)
    (hU : fixedRestrictedRay ω (fixedHalfPlane n a) U)
    (hL0 : L 0 = p i) (hU0 : U 0 = p j)
    (hLg : Coalesce (fixedUnderlying L) (fixedUnderlying g))
    (hUg : Coalesce (fixedUnderlying U) (fixedUnderlying g))
    (hforward : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop) :
    ∃ M : ℕ, ∀ᶠ t in atTop,
      ∀ q : grid.Walk (p b : Z2) (g t : Z2),
        fixedMinimizes ω (fixedHalfPlane n a) q → (g M : Z2) ∈ q.support := by
  obtain ⟨l, s, hLs⟩ := hLg
  obtain ⟨u, t, hUt⟩ := hUg
  let M := s + t
  let lc := l + t
  let uc := u + s
  have hLc (k : ℕ) : L (lc + k) = g (M + k) := by
    apply Subtype.ext
    simpa only [lc, M, Nat.add_assoc] using hLs (t + k)
  have hUc (k : ℕ) : U (uc + k) = g (M + k) := by
    apply Subtype.ext
    simpa only [uc, M, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hUt (s + k)
  obtain ⟨qL, _, hqLs, _⟩ := fixed_restrictedRay_prefix hL lc
  obtain ⟨qU, _, hqUs, _⟩ := fixed_restrictedRay_prefix hU uc
  let pL : grid.Walk (p i : Z2) (g M : Z2) := qL.copy (congrArg Subtype.val hL0)
    (congrArg Subtype.val (by simpa only [Nat.add_zero] using hLc 0))
  let pU : grid.Walk (p j : Z2) (g M : Z2) := qU.copy (congrArg Subtype.val hU0)
    (congrArg Subtype.val (by simpa only [Nat.add_zero] using hUc 0))
  let C := pL.append pU.reverse
  have hCL : pL.support = (List.range (lc + 1)).map (fixedUnderlying L) := by
    simpa only [pL, SimpleGraph.Walk.support_copy] using hqLs
  have hCU : pU.support = (List.range (uc + 1)).map (fixedUnderlying U) := by
    simpa only [pU, SimpleGraph.Walk.support_copy] using hqUs
  have hCH : ∀ v ∈ C.support, v ∈ fixedHalfPlane n a := by
    intro v hv
    simp only [C, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse, hCL, hCU, List.mem_map] at hv
    rcases hv with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact (L k).property
    · exact (U k).property
  have hfar : ∀ᶠ k in atTop, ∀ v ∈ C.support, normalCoord n v < normalCoord n (g k : Z2) := by
    apply (C.support.finite_toSet.eventually_all).2
    intro v _
    exact hforward.eventually (eventually_gt_atTop (normalCoord n v))
  refine ⟨M, ?_⟩
  filter_upwards [hfar, eventually_ge_atTop M] with k hk hkM
  intro q hq
  obtain ⟨v, hvC, hvq⟩ := fixed_finite_boundary_meet n hn a C q hCH hq.1
    (by rw [hp i]; exact fixedBoundaryPoint_normal hn a i)
    (by rw [hp j]; exact fixedBoundaryPoint_normal hn a j)
    (by rw [hp b]; exact fixedBoundaryPoint_normal hn a b)
    (by rw [hp i, hp b]; exact fixedBoundaryPoint_transverse_lt hn a hib)
    (by rw [hp b, hp j]; exact fixedBoundaryPoint_transverse_lt hn a hbj) hk
  let vH : fixedHalfPlane n a := ⟨v, hCH v hvC⟩
  obtain ⟨r, hr, _⟩ := (fixed_restricted_metric hω hties n hn a).2.1 vH (g k)
  have hhit (f : ℕ → fixedHalfPlane n a) (hf : fixedRestrictedRay ω (fixedHalfPlane n a) f)
      (c : ℕ) (hc : ∀ d, f (c + d) = g (M + d))
      (hv : v ∈ (List.range (c + 1)).map (fixedUnderlying f)) : (g M : Z2) ∈ r.support := by
    obtain ⟨d, hd, hed⟩ := List.mem_map.mp hv
    have hdc : d ≤ c := by have := List.mem_range.mp hd; omega
    have htarget : f (c + (k - M)) = g k := by
      simpa only [Nat.add_sub_of_le hkM] using hc (k - M)
    have hr' : fixedMinimizes ω (fixedHalfPlane n a)
        (r.copy (by exact hed.symm) (congrArg Subtype.val htarget.symm)) :=
      fixedMinimizes_copy (x' := f d) (y' := f (c + (k - M))) hr _ _
    have hmem := fixedMinimizes_mem_of_ray hω hties n hn a hf hdc
      (Nat.le_add_right c (k - M)) hr'
    simp only [SimpleGraph.Walk.support_copy] at hmem
    simpa only [show f c = g M by simpa only [Nat.add_zero] using hc 0] using hmem
  have hMr : (g M : Z2) ∈ r.support := by
    simp only [C, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse, hCL, hCU] at hvC
    exact hvC.elim (hhit L hL lc hLc) (hhit U hU uc hUc)
  exact fixedMinimizes_propagate_mem hω hties n hn a hq (v := vH) hvq hr hMr

theorem fixed_exists_ray_of_eventual_merger
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (x : fixedHalfPlane n a) (g : ℕ → fixedHalfPlane n a)
    (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    (M : ℕ) (hM : ∀ᶠ t in atTop,
      ∀ q : grid.Walk (x : Z2) (g t : Z2),
        fixedMinimizes ω (fixedHalfPlane n a) q → (g M : Z2) ∈ q.support) :
    ∃ R : ℕ → fixedHalfPlane n a,
      R 0 = x ∧ fixedRestrictedRay ω (fixedHalfPlane n a) R ∧
        Coalesce (fixedUnderlying R) (fixedUnderlying g) ∧
        fixedPrefixConverges ω (fixedHalfPlane n a) x R g := by
  classical
  obtain ⟨p, hp, _⟩ := (fixed_restricted_metric hω hties n hn a).2.1 x (g M)
  let R : ℕ → fixedHalfPlane n a := fun k =>
    if hk : k ≤ p.length then ⟨p.getVert k, hp.1 _ (p.getVert_mem_support k)⟩
    else g (M + (k - p.length))
  have hR0 : R 0 = x := by
    apply Subtype.ext
    simp only [R, dite_eq_left (Nat.zero_le _), SimpleGraph.Walk.getVert_zero]
  obtain ⟨hadj, hmin⟩ := hg
  have hlate : ∀ᶠ t in atTop, ∀ q : grid.Walk (x : Z2) (g t : Z2),
      fixedMinimizes ω (fixedHalfPlane n a) q →
        q.length = p.length + (t - M) ∧
          ∀ k ≤ q.length, q.getVert k = (R k : Z2) := by
    filter_upwards [hM, eventually_ge_atTop M] with t ht htM
    intro q hq
    let s : grid.Walk (g M : Z2) (g t : Z2) :=
      (raySegment (fixedUnderlying g) hadj M (t - M)).copy rfl
        (congrArg (fun k => (g k : Z2)) (Nat.add_sub_of_le htM))
    have hs : fixedMinimizes ω (fixedHalfPlane n a) s := by
      apply fixedMinimizes_copy (x := g M) (y := g (M + (t - M)))
      refine ⟨?_, hmin M (t - M)⟩
      intro z hz
      rw [Glue.support_raySegment, List.mem_map] at hz
      obtain ⟨k, _, rfl⟩ := hz
      exact (g (M + k)).property
    have hmem := ht q hq
    have heL := ((fixed_restricted_metric hω hties n hn a).2.1 x (g M)).unique
      (fixedMinimizes_takeUntil hq hmem) hp
    have heR := ((fixed_restricted_metric hω hties n hn a).2.1 (g M) (g t)).unique
      (fixedMinimizes_dropUntil hq hmem) hs
    have he : q = p.append s := by
      rw [← heL, ← heR]
      exact (q.take_spec hmem).symm
    have hlen : q.length = p.length + (t - M) := by
      simp only [he, SimpleGraph.Walk.length_append, s, SimpleGraph.Walk.length_copy,
        Glue.length_raySegment]
    refine ⟨hlen, ?_⟩
    intro k hk
    rw [he, SimpleGraph.Walk.getVert_append']
    by_cases hkp : k ≤ p.length
    · simp only [ite_eq_left hkp, R, dite_eq_left hkp]
    · simp only [ite_eq_right hkp, R, dite_eq_right hkp]
      dsimp only [s]
      rw [SimpleGraph.Walk.getVert_copy,
        SimpleGraph.Walk.getVert_eq_support_getElem _ (by
          rw [Glue.length_raySegment]; omega)]
      simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range, fixedUnderlying]
  have hprefix : fixedPrefixConverges ω (fixedHalfPlane n a) x R g := by
    intro K
    filter_upwards [hlate, eventually_ge_atTop (M + K + 1)] with t ht htK
    intro q hq
    obtain ⟨hlen, hagree⟩ := ht q hq
    exact ⟨by omega, fun k hk => hagree k (by omega)⟩
  refine ⟨R, hR0, fixedRestrictedRay_of_approx ?_, ?_, hprefix⟩
  · intro K
    obtain ⟨t, ht⟩ := (hprefix K).exists
    obtain ⟨q, hq, _⟩ := (fixed_restricted_metric hω hties n hn a).2.1 x (g t)
    obtain ⟨hlen, hagree⟩ := ht q hq
    refine ⟨g t, q.copy (congrArg Subtype.val hR0.symm) rfl,
      fixedMinimizes_copy hq _ _, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.length_copy] using hlen.le
    · simpa only [SimpleGraph.Walk.getVert_copy] using hagree
  · refine ⟨p.length + 1, M + 1, fun k => ?_⟩
    simp only [fixedUnderlying, R, dite_eq_right (by omega : ¬ p.length + 1 + k ≤ p.length)]
    rw [show M + (p.length + 1 + k - p.length) = M + 1 + k by omega]

theorem fixedRestrictedRay_eq_of_coalesce
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {R S : ℕ → fixedHalfPlane n a}
    (hR : fixedRestrictedRay ω (fixedHalfPlane n a) R)
    (hS : fixedRestrictedRay ω (fixedHalfPlane n a) S)
    (h0 : R 0 = S 0) (hc : Coalesce (fixedUnderlying R) (fixedUnderlying S)) : R = S := by
  have htree := fixed_restrictedRay_treeLike hω hties n hn a hR hS h0
  obtain ⟨i, j, hij⟩ := hc
  funext k
  exact Subtype.ext ((htree (i + k) (j + k) (hij k)).2 k (by omega))

theorem fixedPrefixConverges_of_coalesce {ω : Config} {H : Set Z2} {x : H}
    {R g h : ℕ → H} (hR : fixedPrefixConverges ω H x R g)
    (hc : Coalesce (fixedUnderlying g) (fixedUnderlying h)) :
    fixedPrefixConverges ω H x R h := by
  obtain ⟨i, j, hij⟩ := hc
  intro K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hR K)
  refine eventually_atTop.mpr ⟨j + N, ?_⟩
  intro t ht q hq
  have he : g (i + (t - j)) = h t := by
    apply Subtype.ext
    simpa only [Nat.add_sub_of_le (by omega : j ≤ t)] using hij (t - j)
  have hq' := fixedMinimizes_copy (y' := g (i + (t - j))) hq rfl
    (congrArg Subtype.val he.symm)
  simpa only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.getVert_copy] using
    hN (i + (t - j)) (by omega) _ hq'

theorem fixedRestrictedLimits_of_coalesce {ω : Config} {H : Set Z2}
    {g h : ℕ → H} {B : H → H → ℝ} (hB : fixedRestrictedLimits ω H g B)
    (hc : Coalesce (fixedUnderlying g) (fixedUnderlying h)) : fixedRestrictedLimits ω H h B := by
  obtain ⟨i, j, hij⟩ := hc
  intro x y
  apply (tendsto_add_atTop_iff_nat j).mp
  have hg := (hB x y).comp (tendsto_add_atTop_nat i)
  have he (k : ℕ) : g (i + k) = h (j + k) := Subtype.ext (hij k)
  simpa only [Function.comp_def, Nat.add_comm _ i, Nat.add_comm _ j, he] using hg

end AhlbergHoffman.A2.PartA
