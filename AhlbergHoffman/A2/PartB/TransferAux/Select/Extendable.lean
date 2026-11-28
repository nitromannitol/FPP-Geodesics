/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Metric.PathEdges
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Measurable extendability of a finite ray prefix

A finite prefix extends to a ray exactly when it extends to geodesic walks of arbitrarily large
length. The latter condition is a countable combination of measurable finite-walk events; compactness
of the rooted path box supplies the limiting ray.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Transfer

/-- A fixed prefix has geodesic extensions of arbitrarily large length. -/
def HasLongGeodesicExtension (v : ℤ × ℤ) (n : ℕ) (s : ℕ → ℤ × ℤ) (ω : Config) : Prop :=
  ∀ N, n ≤ N → ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ N ≤ p.length ∧
    ∀ i ≤ n, p.getVert i = s i

/-- Some ray from `v` has the prescribed prefix through index `n`. -/
def HasRayPrefix (v : ℤ × ℤ) (n : ℕ) (s : ℕ → ℤ × ℤ) (ω : Config) : Prop :=
  ∃ g ∈ rays ω v, ∀ i ≤ n, g i = s i

/-- A prefix represented by its first `n + 1` vertices. -/
def HasRayPrefixFin (v : ℤ × ℤ) (n : ℕ) (s : Fin (n + 1) → ℤ × ℤ) (ω : Config) : Prop :=
  ∃ g ∈ rays ω v, ∀ i, g i.val = s i

/-- The sequence represented by a finite prefix, continued constantly after its last vertex. -/
def finitePrefixSequence (n : ℕ) (s : Fin (n + 1) → ℤ × ℤ) : ℕ → ℤ × ℤ :=
  fun i => s ⟨min i n, by omega⟩

theorem hasRayPrefix_iff_fin (v : ℤ × ℤ) (n : ℕ) (s : ℕ → ℤ × ℤ) (ω : Config) :
    HasRayPrefix v n s ω ↔ HasRayPrefixFin v n (fun i => s i) ω := by
  constructor
  · rintro ⟨g, hg, hgs⟩
    exact ⟨g, hg, fun i => hgs i.val (by omega)⟩
  · rintro ⟨g, hg, hgs⟩
    exact ⟨g, hg, fun i hi => hgs ⟨i, by omega⟩⟩

theorem hasRayPrefix_iff_longGeodesicExtension (v : ℤ × ℤ) (n : ℕ)
    (s : ℕ → ℤ × ℤ) (ω : Config) :
    HasRayPrefix v n s ω ↔ HasLongGeodesicExtension v n s ω := by
  constructor
  · rintro ⟨g, hg, hgs⟩ N hN
    obtain ⟨p, hp, hlen, hpg⟩ := R418.Trap.exists_walk_of_ray hg N
    refine ⟨g N, p, hp, hlen.symm.le, ?_⟩
    intro i hi
    rw [hpg i (hi.trans hN), hgs i hi]
  · intro hlong
    classical
    have hw : ∀ N, ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ N ≤ p.length ∧
        ∀ i ≤ n, p.getVert i = s i := by
      intro N
      obtain ⟨z, p, hp, hlen, hprefix⟩ := hlong (max n N) (le_max_left ..)
      exact ⟨z, p, hp, (le_max_right ..).trans hlen, hprefix⟩
    choose z p hp hlen hprefix using hw
    let f : ℕ → ℕ → ℤ × ℤ := fun N i => (p N).getVert i
    have hf : ∀ N, f N ∈ R418.Trap.pathBox v := fun N =>
      R418.Trap.getVert_mem_pathBox (p N)
    obtain ⟨g, hgbox, φ, hφ, hconv⟩ := R418.Trap.isCompact_pathBox v |>.tendsto_subseq hf
    have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hagree (k : ℕ) : ∀ᶠ j in atTop, R418.Trap.Agree k (f (φ j)) g :=
      hconv.eventually (R418.Trap.agree_mem_nhds g k)
    have happrox : ∀ k, ∃ z, ∃ q : grid.Walk v z, IsGeodesic ω q ∧ k ≤ q.length ∧
        ∀ i ≤ k, q.getVert i = g i := by
      intro k
      obtain ⟨j, hj⟩ := ((hagree k).and (hφtop.eventually_ge_atTop k)).exists
      exact ⟨z (φ j), p (φ j), hp (φ j), hj.2.trans (hlen (φ j)), fun i hi => hj.1 i hi⟩
    have hg : g ∈ rays ω v := R418.Trap.mem_rays_of_approx happrox
    have hgs : ∀ i ≤ n, g i = s i := by
      obtain ⟨j, hj⟩ := ((hagree n).and (hφtop.eventually_ge_atTop n)).exists
      intro i hi
      calc
        g i = (f (φ j)) i := (hj.1 i hi).symm
        _ = s i := hprefix (φ j) i hi
    exact ⟨g, hg, hgs⟩

theorem measurableSet_hasLongGeodesicExtension (v : ℤ × ℤ) (n : ℕ)
    (s : ℕ → ℤ × ℤ) : MeasurableSet {ω : Config | HasLongGeodesicExtension v n s ω} := by
  classical
  have hwalk (N : ℕ) (z : ℤ × ℤ) (p : grid.Walk v z) :
      MeasurableSet {ω : Config | IsGeodesic ω p ∧ N ≤ p.length ∧
        ∀ i ≤ n, p.getVert i = s i} := by
    have hgeo : MeasurableSet {ω : Config | IsGeodesic ω p} := by
      change MeasurableSet {ω : Config | walkCost ω p = passageTime ω v z}
      exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime v z)
    have hfixedSet : MeasurableSet {ω : Config | N ≤ p.length ∧
        ∀ i ≤ n, p.getVert i = s i} := by
      by_cases hfixed : N ≤ p.length ∧ ∀ i ≤ n, p.getVert i = s i
      · simp [hfixed]
      · simp [hfixed]
    exact hgeo.inter hfixedSet
  have hExists (N : ℕ) : MeasurableSet {ω : Config |
      ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ N ≤ p.length ∧
        ∀ i ≤ n, p.getVert i = s i} := by
    rw [show {ω : Config | ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ N ≤ p.length ∧
        ∀ i ≤ n, p.getVert i = s i} =
      ⋃ z, ⋃ p : grid.Walk v z, {ω : Config | IsGeodesic ω p ∧ N ≤ p.length ∧
        ∀ i ≤ n, p.getVert i = s i} by ext ω; simp]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion (hwalk N z)
  change MeasurableSet {ω : Config | ∀ N, n ≤ N →
    ∃ z, ∃ p : grid.Walk v z, IsGeodesic ω p ∧ N ≤ p.length ∧
      ∀ i ≤ n, p.getVert i = s i}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun N => by
    by_cases hN : n ≤ N
    · simpa [hN] using hExists N
    · simp [hN]

theorem measurableSet_hasRayPrefix (v : ℤ × ℤ) (n : ℕ) (s : ℕ → ℤ × ℤ) :
    MeasurableSet {ω : Config | HasRayPrefix v n s ω} := by
  have heq : {ω : Config | HasRayPrefix v n s ω} =
      {ω : Config | HasLongGeodesicExtension v n s ω} := by
    ext ω
    exact hasRayPrefix_iff_longGeodesicExtension v n s ω
  rw [heq]
  exact measurableSet_hasLongGeodesicExtension v n s

theorem measurableSet_hasRayPrefixFin (v : ℤ × ℤ) (n : ℕ)
    (s : Fin (n + 1) → ℤ × ℤ) :
    MeasurableSet {ω : Config | HasRayPrefixFin v n s ω} := by
  have heq : {ω : Config | HasRayPrefixFin v n s ω} =
      {ω : Config | HasRayPrefix v n (finitePrefixSequence n s) ω} := by
    ext ω
    constructor
    · rintro ⟨g, hg, hgs⟩
      refine ⟨g, hg, fun i hi => ?_⟩
      simpa [finitePrefixSequence, min_eq_left hi] using hgs ⟨i, by omega⟩
    · rintro ⟨g, hg, hgs⟩
      refine ⟨g, hg, fun i => ?_⟩
      have hi : i.val ≤ n := by omega
      simpa [finitePrefixSequence, min_eq_left hi] using hgs i.val hi
  rw [heq]
  exact measurableSet_hasRayPrefix v n (finitePrefixSequence n s)

theorem measurableSet_hasRayPrefix_comp (v : ℤ × ℤ) (n : ℕ)
    (s : Config → ℕ → ℤ × ℤ) (hs : Measurable s) :
    MeasurableSet {ω : Config | HasRayPrefix v n (s ω) ω} := by
  let t : Config → Fin (n + 1) → ℤ × ℤ := fun ω i => s ω i.val
  have ht : Measurable t := by
    apply measurable_pi_iff.2
    intro i
    exact (measurable_pi_apply i.val).comp hs
  have heq : {ω : Config | HasRayPrefix v n (s ω) ω} =
      ⋃ q : Fin (n + 1) → ℤ × ℤ,
        {ω : Config | t ω = q} ∩ {ω : Config | HasRayPrefixFin v n q ω} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨t ω, rfl, (hasRayPrefix_iff_fin v n (s ω) ω).1 h⟩
    · rintro ⟨q, hq, hqray⟩
      subst q
      exact (hasRayPrefix_iff_fin v n (s ω) ω).2 hqray
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (ht (measurableSet_singleton q)).inter (measurableSet_hasRayPrefixFin v n q)

end AhlbergHoffman.A2.PartB.Transfer
