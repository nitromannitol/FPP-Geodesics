/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionOutputAux
public import AhlbergHoffman.A2.PartB.TransferAux.Select.Extendable

/-!
# Borel extendability of prefixes in a fusion class

The fusion class `S(ω, v, Q, C)` is closed under prefix limits, and the event that some member has a
prescribed prefix is Borel.  Both follow from a finite-level relaxation `fusionApprox` whose conjunction
over all levels is membership, which depends on finitely many coordinates, and whose levels are
compactly consistent in the rooted path space.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD



/-- The finite level at which the relaxation `fusionApprox` is read. -/
def fusionLevel (Q : List (ℤ × ℤ)) (C : List Connector) (n N : ℕ) : ℕ :=
  N + n + Q.length + (C.map fun c => c.2.2).sum

/-- Level-`N` relaxation of membership in the fusion class with prefix `s` below `n`. -/
def fusionApprox (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (s : ℕ → ℤ × ℤ) (n N : ℕ)
    (ω : Config) (h : ℕ → ℤ × ℤ) : Prop :=
  (∃ z, ∃ w : grid.Walk v z, IsGeodesic ω w ∧ fusionLevel Q C n N ≤ w.length ∧
      ∀ i ≤ fusionLevel Q C n N, w.getVert i = h i) ∧
    (∀ i (hi : i < Q.length), h (i + 1) = Q[i]) ∧ (∀ i < n, h i = s i) ∧
    ∀ c ∈ C, (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2 ∧
      ∃ z, ∃ w : grid.Walk c.1 z, IsGeodesic ω w ∧ N ≤ w.length ∧
        ∀ i ≤ N, w.getVert i = connectorRay c.1 c.2.1 h c.2.2 i

theorem fusionLevel_mono (Q : List (ℤ × ℤ)) (C : List Connector) (n : ℕ) {N N' : ℕ} (h : N ≤ N') :
    fusionLevel Q C n N ≤ fusionLevel Q C n N' := by
  unfold fusionLevel; omega

theorem fusionApprox_mono {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {C : List Connector} {s : ℕ → ℤ × ℤ}
    {n N N' : ℕ} {ω : Config} {h : ℕ → ℤ × ℤ} (hN : N ≤ N') (hR : fusionApprox v Q C s n N' ω h) :
    fusionApprox v Q C s n N ω h := by
  obtain ⟨⟨z, w, hg, hl, hm⟩, hQ, hs, hC⟩ := hR
  have hM := fusionLevel_mono Q C n hN
  refine ⟨⟨z, w, hg, hM.trans hl, fun i hi => hm i (hi.trans hM)⟩, hQ, hs, fun c hc => ?_⟩
  obtain ⟨h1, z', w', hg', hl', hm'⟩ := hC c hc
  exact ⟨h1, z', w', hg', hN.trans hl', fun i hi => hm' i (hi.trans hN)⟩

theorem fusionApprox_congr {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {C : List Connector} {s : ℕ → ℤ × ℤ}
    {n N : ℕ} {ω : Config} {h h' : ℕ → ℤ × ℤ}
    (hagree : ∀ i ≤ fusionLevel Q C n N, h i = h' i) (hR : fusionApprox v Q C s n N ω h) :
    fusionApprox v Q C s n N ω h' := by
  obtain ⟨⟨z, w, hg, hl, hm⟩, hQ, hs, hC⟩ := hR
  have hn : n ≤ fusionLevel Q C n N := by unfold fusionLevel; omega
  have hQl : Q.length ≤ fusionLevel Q C n N := by unfold fusionLevel; omega
  refine ⟨⟨z, w, hg, hl, fun i hi => (hm i hi).trans (hagree i hi)⟩,
    fun i hi => ?_, fun i hi => ?_, fun c hc => ?_⟩
  · rw [← hagree (i + 1) (by omega)]; exact hQ i hi
  · rw [← hagree i (by omega)]; exact hs i hi
  · obtain ⟨h1, z', w', hg', hl', hm'⟩ := hC c hc
    have hq : c.2.2 ≤ (C.map fun c => c.2.2).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hc)
    have hq' : c.2.2 ≤ fusionLevel Q C n N := by unfold fusionLevel; omega
    refine ⟨h1.trans (hagree _ hq'), z', w', hg', hl', fun i hi => ?_⟩
    rw [hm' i hi]
    unfold connectorRay
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases hk : i ≤ c.2.1.length
      · simp [h0, hk]
      · simp only [h0, hk, dite_false]
        exact hagree _ (by unfold fusionLevel; omega)

theorem forall_fusionApprox_iff (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector)
    (s : ℕ → ℤ × ℤ) (n : ℕ) (ω : Config) (h : ℕ → ℤ × ℤ) :
    (∀ N, fusionApprox v Q C s n N ω h) ↔
      h ∈ fusionClass ω v Q C ∧ ∀ i < n, h i = s i := by
  constructor
  · intro hR
    obtain ⟨-, hQ, hs, hC0⟩ := hR 0
    have hray : h ∈ rays ω v := by
      refine R418.Trap.mem_rays_of_approx fun k => ?_
      obtain ⟨⟨z, w, hg, hl, hm⟩, -⟩ := hR k
      have : k ≤ fusionLevel Q C n k := by unfold fusionLevel; omega
      exact ⟨z, w, hg, this.trans hl, fun i hi => hm i (hi.trans this)⟩
    refine ⟨⟨⟨hray, hQ⟩, fun c hc => ⟨(hC0 c hc).1, ?_⟩⟩, hs⟩
    refine R418.Trap.mem_rays_of_approx fun k => ?_
    obtain ⟨-, -, -, hC⟩ := hR k
    obtain ⟨-, z, w, hg, hl, hm⟩ := hC c hc
    exact ⟨z, w, hg, hl, hm⟩
  · rintro ⟨⟨⟨hray, hQ⟩, hC⟩, hs⟩ N
    obtain ⟨p, hp, hlen, hpg⟩ := R418.Trap.exists_walk_of_ray hray (fusionLevel Q C n N)
    refine ⟨⟨_, p, hp, hlen.symm.le, hpg⟩, hQ, hs, fun c hc => ⟨(hC c hc).1, ?_⟩⟩
    obtain ⟨p', hp', hlen', hpg'⟩ := R418.Trap.exists_walk_of_ray (hC c hc).2 N
    exact ⟨_, p', hp', hlen'.symm.le, hpg'⟩

/-- Compactness: if every level is satisfiable then some path satisfies all levels. -/
theorem exists_forall_fusionApprox (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector)
    (s : ℕ → ℤ × ℤ) (n : ℕ) (ω : Config)
    (hex : ∀ N, ∃ h, fusionApprox v Q C s n N ω h) : ∃ g, ∀ N, fusionApprox v Q C s n N ω g := by
  classical
  choose h hh using hex
  let G : ℕ → ℕ → ℤ × ℤ := fun N i => h N (min i (fusionLevel Q C n N))
  have hGagree : ∀ N, ∀ i ≤ fusionLevel Q C n N, h N i = G N i := fun N i hi => by
    simp [G, min_eq_left hi]
  have hGR : ∀ N, fusionApprox v Q C s n N ω (G N) := fun N =>
    fusionApprox_congr (hGagree N) (hh N)
  have hGbox : ∀ N, G N ∈ R418.Trap.pathBox v := by
    intro N
    obtain ⟨⟨z, w, hg, hl, hm⟩, -⟩ := hGR N
    have hM : ∀ i ≤ fusionLevel Q C n N, w.getVert i = G N i := fun i hi => hm i hi
    refine R418.Trap.mem_pathBox ?_ fun k => ?_
    · rw [← hM 0 (Nat.zero_le _)]; simp
    · by_cases hk : k < fusionLevel Q C n N
      · right
        rw [← hM k hk.le, ← hM (k + 1) hk]
        exact w.adj_getVert_succ (by omega)
      · left
        simp only [G]
        rw [min_eq_right (by omega), min_eq_right (by omega)]
  obtain ⟨g, -, φ, hφ, hconv⟩ := R418.Trap.isCompact_pathBox v |>.tendsto_subseq hGbox
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨g, fun N => ?_⟩
  have hag : ∀ᶠ j in atTop, R418.Trap.Agree (fusionLevel Q C n N) (G (φ j)) g :=
    hconv.eventually (R418.Trap.agree_mem_nhds g _)
  obtain ⟨j, hj1, hj2⟩ := (hag.and (hφtop.eventually_ge_atTop N)).exists
  exact fusionApprox_congr (fun i hi => hj1 i hi) (fusionApprox_mono hj2 (hGR (φ j)))

/-- The set of configurations with a geodesic walk from `x` of the given length matching `f`. -/
theorem measurableSet_exists_geodesic_match (x : ℤ × ℤ) (L N : ℕ) (f : ℕ → ℤ × ℤ) :
    MeasurableSet {ω : Config | ∃ z, ∃ w : grid.Walk x z, IsGeodesic ω w ∧ L ≤ w.length ∧
      ∀ i ≤ N, w.getVert i = f i} := by
  classical
  have hwalk (z : ℤ × ℤ) (w : grid.Walk x z) :
      MeasurableSet {ω : Config | IsGeodesic ω w ∧ L ≤ w.length ∧ ∀ i ≤ N, w.getVert i = f i} := by
    have hgeo : MeasurableSet {ω : Config | IsGeodesic ω w} := by
      change MeasurableSet {ω : Config | walkCost ω w = passageTime ω x z}
      exact measurableSet_eq_fun (Shape.measurable_walkCost w) (Shape.measurable_passageTime x z)
    have hfixedSet : MeasurableSet {ω : Config | L ≤ w.length ∧ ∀ i ≤ N, w.getVert i = f i} := by
      by_cases hfixed : L ≤ w.length ∧ ∀ i ≤ N, w.getVert i = f i
      · simp [hfixed]
      · simp [hfixed]
    exact hgeo.inter hfixedSet
  rw [show {ω : Config | ∃ z, ∃ w : grid.Walk x z, IsGeodesic ω w ∧ L ≤ w.length ∧
        ∀ i ≤ N, w.getVert i = f i} =
      ⋃ z, ⋃ w : grid.Walk x z, {ω : Config | IsGeodesic ω w ∧ L ≤ w.length ∧
        ∀ i ≤ N, w.getVert i = f i} by ext ω; simp]
  exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion (hwalk z)

theorem measurableSet_fusionApprox (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector)
    (s : ℕ → ℤ × ℤ) (n N : ℕ) (h : ℕ → ℤ × ℤ) :
    MeasurableSet {ω : Config | fusionApprox v Q C s n N ω h} := by
  have hC : MeasurableSet {ω : Config | ∀ c ∈ C, (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) =
      h c.2.2 ∧ ∃ z, ∃ w : grid.Walk c.1 z, IsGeodesic ω w ∧ N ≤ w.length ∧
        ∀ i ≤ N, w.getVert i = connectorRay c.1 c.2.1 h c.2.2 i} := by
    have : {ω : Config | ∀ c ∈ C, (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) =
      h c.2.2 ∧ ∃ z, ∃ w : grid.Walk c.1 z, IsGeodesic ω w ∧ N ≤ w.length ∧
        ∀ i ≤ N, w.getVert i = connectorRay c.1 c.2.1 h c.2.2 i} =
        ⋂ c ∈ {c | c ∈ C}, ({ω : Config | (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) =
      h c.2.2} ∩ {ω : Config | ∃ z, ∃ w : grid.Walk c.1 z, IsGeodesic ω w ∧ N ≤ w.length ∧
        ∀ i ≤ N, w.getVert i = connectorRay c.1 c.2.1 h c.2.2 i}) := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun c _ => ?_
    exact (MeasurableSet.const _).inter (measurableSet_exists_geodesic_match _ _ _ _)
  have hQ : MeasurableSet {ω : Config | (∀ i (hi : i < Q.length), h (i + 1) = Q[i]) ∧
      ∀ i < n, h i = s i} := MeasurableSet.const _
  exact (measurableSet_exists_geodesic_match _ _ _ _).inter ((MeasurableSet.const
    (∀ i (hi : i < Q.length), h (i + 1) = Q[i])).inter
      ((MeasurableSet.const (∀ i < n, h i = s i)).inter hC))

theorem measurableSet_lexExt_fusionClass (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector)
    (s : ℕ → ℤ × ℤ) (n : ℕ) :
    MeasurableSet {ω : Config | lexExt (fun ω => fusionClass ω v Q C) ω s n} := by
  classical
  have hiff : ∀ ω : Config, lexExt (fun ω => fusionClass ω v Q C) ω s n ↔
      ∀ N, ∃ q : Fin (fusionLevel Q C n N + 1) → ℤ × ℤ,
        fusionApprox v Q C s n N ω (fun i => if hi : i < fusionLevel Q C n N + 1 then q ⟨i, hi⟩
          else 0) := by
    intro ω
    constructor
    · rintro ⟨h, hh, hs⟩ N
      have := (forall_fusionApprox_iff v Q C s n ω h).2 ⟨hh, hs⟩ N
      refine ⟨fun i => h i, fusionApprox_congr (fun i hi => ?_) this⟩
      simp [Nat.lt_succ_of_le hi]
    · intro hq
      obtain ⟨g, hg⟩ := exists_forall_fusionApprox v Q C s n ω fun N => by
        obtain ⟨q, hq⟩ := hq N
        exact ⟨_, hq⟩
      obtain ⟨hg1, hg2⟩ := (forall_fusionApprox_iff v Q C s n ω g).1 hg
      exact ⟨g, hg1, hg2⟩
  have : {ω : Config | lexExt (fun ω => fusionClass ω v Q C) ω s n} =
      ⋂ N, ⋃ q : Fin (fusionLevel Q C n N + 1) → ℤ × ℤ,
        {ω : Config | fusionApprox v Q C s n N ω (fun i => if hi : i < fusionLevel Q C n N + 1 then
          q ⟨i, hi⟩ else 0)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]; exact hiff ω
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun q =>
    measurableSet_fusionApprox _ _ _ _ _ _ _

theorem fusionClass_closed (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    (g : ℕ → ℤ × ℤ) (hg : ∀ n, ∃ h ∈ fusionClass ω v Q C, ∀ i < n, h i = g i) :
    g ∈ fusionClass ω v Q C := by
  have : ∀ N, fusionApprox v Q C g 0 N ω g := fun N => by
    obtain ⟨h, hh, hagree⟩ := hg (fusionLevel Q C 0 N + 1)
    exact fusionApprox_congr (fun i hi => hagree i (by omega))
      ((forall_fusionApprox_iff v Q C g 0 ω h).2 ⟨hh, fun i hi => by omega⟩ N)
  exact ((forall_fusionApprox_iff v Q C g 0 ω g).1 this).1

end AhlbergHoffman.A2.PartD
