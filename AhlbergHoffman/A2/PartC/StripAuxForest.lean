/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripAuxMetric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Adjoining finite geodesics to a forest

This is the graph theoretic part of the strip lemma. The planar interval property is a
hypothesis of the final helper and is proved separately.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open SimpleGraph Set

/-- The spanning graph consisting of the edges of a walk. -/
def stripWalkGraph {u v : ℤ × ℤ} (p : grid.Walk u v) : SimpleGraph (ℤ × ℤ) :=
  fromEdgeSet {e | e ∈ p.edges}

theorem stripWalkGraph_nil (u : ℤ × ℤ) :
    stripWalkGraph (Walk.nil : grid.Walk u u) = ⊥ := by
  simp only [stripWalkGraph, Walk.edges_nil, List.not_mem_nil, Set.ofPred_false,
    fromEdgeSet_empty]

theorem stripWalkGraph_cons {u v w : ℤ × ℤ} (h : grid.Adj u v) (p : grid.Walk v w) :
    stripWalkGraph (Walk.cons h p) = stripWalkGraph p ⊔ edge u v := by
  have he : {e | e ∈ (Walk.cons h p).edges} = {s(u, v)} ∪ {e | e ∈ p.edges} := by
    ext e
    simp only [Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff]
  rw [stripWalkGraph, he, fromEdgeSet_union, sup_comm]
  rfl

theorem stripWalkGraph_reverse {u v : ℤ × ℤ} (p : grid.Walk u v) :
    stripWalkGraph p.reverse = stripWalkGraph p := by
  simp only [stripWalkGraph, Walk.edges_reverse, List.mem_reverse]

/-- A geodesic may be adjoined to a forest if every segment between existing vertices is
already in the forest. The proof removes a new endpoint, and hence an isolated vertex,
until both endpoints are existing vertices. -/
theorem strip_isAcyclic_sup_geodesic {ω : Config} (hω : IsMetricConfig ω)
    {G : SimpleGraph (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (hG : G.IsAcyclic)
    (hGS : ∀ {x y}, G.Adj x y → x ∈ S) {u v : ℤ × ℤ} (p : grid.Walk u v)
    (hp : IsGeodesic ω p)
    (hseg : ∀ {a b} (r : grid.Walk a b), IsGeodesic ω r → r.support ⊆ p.support →
      a ∈ S → b ∈ S → ∀ e ∈ r.edges, e ∈ G.edgeSet) :
    (G ⊔ stripWalkGraph p).IsAcyclic := by
  classical
  have aux : ∀ n, ∀ {a b : ℤ × ℤ} (r : grid.Walk a b), r.length = n →
      IsGeodesic ω r →
      (∀ {x y} (t : grid.Walk x y), IsGeodesic ω t → t.support ⊆ r.support →
        x ∈ S → y ∈ S → ∀ e ∈ t.edges, e ∈ G.edgeSet) →
      (G ⊔ stripWalkGraph r).IsAcyclic := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b r hr hgeo hsegments
      have peel : ∀ {x y : ℤ × ℤ} (t : grid.Walk x y), t.length = n →
          IsGeodesic ω t →
          (∀ {c d} (s : grid.Walk c d), IsGeodesic ω s → s.support ⊆ t.support →
            c ∈ S → d ∈ S → ∀ e ∈ s.edges, e ∈ G.edgeSet) →
          x ∉ S → (G ⊔ stripWalkGraph t).IsAcyclic := by
        intro x y t ht htgeo htsegments hx
        cases t with
        | nil => simpa only [stripWalkGraph_nil, sup_bot_eq] using hG
        | @cons x z y hxz t =>
          have hpath := (Walk.cons_isPath_iff hxz t).1 (Glue.isPath_of_isGeodesic hω.1 htgeo)
          have ht' := strip_isGeodesic_subwalk hω htgeo (Walk.isSubwalk_cons t hxz)
          have hacyc := ih t.length (by simp only [Walk.length_cons] at ht; omega) t rfl ht'
            (fun s hs hss => htsegments s hs
              (fun q hq => List.mem_cons_of_mem _ (hss hq)))
          have hisolated : (G ⊔ stripWalkGraph t).neighborSet x = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.2
            intro q hq
            rcases hq with hq | hq
            · exact hx (hGS hq)
            · exact hpath.2 (t.fst_mem_support_of_mem_edges hq.1)
          have hnreach : ¬ (G ⊔ stripWalkGraph t).Reachable x z :=
            not_reachable_of_neighborSet_left_eq_empty hxz.ne hisolated
          rw [stripWalkGraph_cons, ← sup_assoc]
          exact hacyc.sup_edge_of_not_reachable hnreach
      by_cases ha : a ∈ S
      · by_cases hb : b ∈ S
        · have hle : stripWalkGraph r ≤ G := by
            intro x y hxy
            exact hsegments r hgeo (fun _ hz => hz) ha hb _ hxy.1
          exact hG.anti (sup_le le_rfl hle)
        · have hrevg : IsGeodesic ω r.reverse := strip_isGeodesic_reverse hgeo
          have hrevseg : ∀ {x y} (t : grid.Walk x y), IsGeodesic ω t →
              t.support ⊆ r.reverse.support → x ∈ S → y ∈ S →
              ∀ e ∈ t.edges, e ∈ G.edgeSet := by
            intro x y t ht hts
            apply hsegments t ht
            intro z hz
            have := hts hz
            simpa only [Walk.support_reverse, List.mem_reverse] using this
          have := peel r.reverse (by simpa only [Walk.length_reverse] using hr)
            hrevg hrevseg hb
          simpa only [stripWalkGraph_reverse] using this
      · exact peel r hr hgeo hsegments ha
  exact aux p.length p rfl hp hseg

/-- The interval property for an ordered family of geodesics implies that every finite union
of its edges is acyclic. -/
theorem strip_forest_of_interval {ω : Config} (hω : IsMetricConfig ω) {I : Set ℤ}
    {u v : ℤ → ℤ × ℤ} (p : ∀ i, grid.Walk (u i) (v i))
    (hp : ∀ i ∈ I, IsGeodesic ω (p i))
    (hinterval : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i < j → j < k →
      ∀ z ∈ (p i).support, z ∈ (p k).support → z ∈ (p j).support) :
    ∀ F : Finset ℤ, (F : Set ℤ) ⊆ I →
      (fromEdgeSet (⋃ i ∈ F, {e | e ∈ (p i).edges})).IsAcyclic := by
  classical
  intro F
  induction F using Finset.induction_on_max with
  | empty =>
    intro _
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      fromEdgeSet_empty, isAcyclic_bot]
  | @insert k F hmax ih =>
    intro hFI
    have hkI : k ∈ I := hFI (Finset.mem_insert_self _ _)
    have hFI' : (F : Set ℤ) ⊆ I := fun i hi => hFI (Finset.mem_insert_of_mem hi)
    let G := fromEdgeSet (⋃ i ∈ F, {e | e ∈ (p i).edges})
    let S : Set (ℤ × ℤ) := {z | ∃ i ∈ F, z ∈ (p i).support}
    have hGS : ∀ {x y}, G.Adj x y → x ∈ S := by
      intro x y hxy
      obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.1 hxy.1
      exact ⟨i, hi, (p i).fst_mem_support_of_mem_edges he⟩
    have hseg : ∀ {a b} (r : grid.Walk a b), IsGeodesic ω r →
        r.support ⊆ (p k).support → a ∈ S → b ∈ S → ∀ e ∈ r.edges, e ∈ G.edgeSet := by
      intro a b r hr hrs ha hb
      obtain ⟨i, hiF, hai⟩ := ha
      obtain ⟨j, hjF, hbj⟩ := hb
      let m := max i j
      have hmF : m ∈ F := by
        rcases max_choice i j with h | h
        · simpa only [m, h] using hiF
        · simpa only [m, h] using hjF
      have him : i ≤ m := le_max_left _ _
      have hjm : j ≤ m := le_max_right _ _
      have hmk : m < k := hmax m hmF
      have ham : a ∈ (p m).support := by
        rcases him.eq_or_lt with h | h
        · exact h ▸ hai
        · exact hinterval i (hFI' hiF) m (hFI' hmF) k hkI h hmk a hai
            (hrs (Walk.start_mem_support r))
      have hbm : b ∈ (p m).support := by
        rcases hjm.eq_or_lt with h | h
        · exact h ▸ hbj
        · exact hinterval j (hFI' hjF) m (hFI' hmF) k hkI h hmk b hbj
            (hrs (Walk.end_mem_support r))
      have hre := (strip_geodesic_subset hω (hp m (hFI' hmF)) hr ham hbm).2
      intro e he
      change e ∈ (fromEdgeSet _).edgeSet
      rw [edgeSet_fromEdgeSet]
      exact ⟨Set.mem_iUnion₂.2 ⟨m, hmF, hre he⟩,
        grid.not_isDiag_of_mem_edgeSet ((p m).edges_subset_edgeSet (hre he))⟩
    have hacyc := strip_isAcyclic_sup_geodesic hω (ih hFI') hGS (p k) (hp k hkI) hseg
    have heq : fromEdgeSet (⋃ i ∈ insert k F, {e | e ∈ (p i).edges}) = G ⊔ stripWalkGraph (p k) := by
      rw [show (⋃ i ∈ insert k F, {e | e ∈ (p i).edges}) =
          {e | e ∈ (p k).edges} ∪ ⋃ i ∈ F, {e | e ∈ (p i).edges} by
        ext e
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_ofPred_eq,
          Set.mem_union]
        aesop]
      rw [fromEdgeSet_union, sup_comm]
      rfl
    rw [heq]
    exact hacyc

end AhlbergHoffman.A2.PartC
