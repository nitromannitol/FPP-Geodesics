/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.Shape.Radial
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurability of the disjoint-ray packing number

For a fixed box and a fixed number of rays, encode each ray by its root and its word of four
nearest-neighbour directions. The code space is compact. The conditions that the coded paths are
simple, mutually disjoint, and geodesic on every finite segment form a closed relation; projecting
that relation gives the closed packing threshold events.
-/

@[expose] public section

open MeasureTheory Set Topology
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartC

private abbrev PackingRoot (n : ℕ) :=
  {x : ℤ × ℤ // max |x.1| |x.2| ≤ (n : ℤ)}

private abbrev PackingCode (j n : ℕ) :=
  (Fin j → PackingRoot n) × (Fin j → ℕ → Fin 4)

private def packingStep (d : Fin 4) : ℤ × ℤ :=
  if d.val = 0 then (1, 0) else if d.val = 1 then (-1, 0) else
    if d.val = 2 then (0, 1) else (0, -1)

private theorem exists_step_of_adj {x y : ℤ × ℤ} (h : grid.Adj x y) :
    ∃ d : Fin 4, y = x + packingStep d := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩
  · rcases h with h | h
    · exact ⟨0, by simpa [packingStep, Prod.ext_iff] using h⟩
    · exact ⟨2, by simpa [packingStep, Prod.ext_iff] using h⟩
  · rcases h with h | h
    · refine ⟨1, ?_⟩
      simp [packingStep, Prod.ext_iff] at *
      omega
    · refine ⟨3, ?_⟩
      simp [packingStep, Prod.ext_iff] at *
      omega

private def packingPath {j n : ℕ} (c : PackingCode j n) (i : Fin j) : ℕ → ℤ × ℤ
  | 0 => (c.1 i).1
  | k + 1 => packingPath c i k + packingStep (c.2 i k)

private theorem grid_adj_add_packingStep (x : ℤ × ℤ) (d : Fin 4) :
    grid.Adj x (x + packingStep d) := by
  fin_cases d <;> simp [packingStep, grid, SimpleGraph.fromRel_adj, Prod.ext_iff]

private theorem packingPath_adj {j n : ℕ} (c : PackingCode j n) (i : Fin j) (k : ℕ) :
    grid.Adj (packingPath c i k) (packingPath c i (k + 1)) := by
  exact grid_adj_add_packingStep _ _

private theorem finite_packingRoot (n : ℕ) : Finite (PackingRoot n) := by
  let S : Set (ℤ × ℤ) := Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n
  have hS : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let : Finite S := hS
  let f : PackingRoot n → S := fun x => ⟨x.1, by
    have hx : |x.1.1| ≤ (n : ℤ) := le_trans (le_max_left _ _) x.2
    have hy : |x.1.2| ≤ (n : ℤ) := le_trans (le_max_right _ _) x.2
    rw [abs_le] at hx hy
    change x.1.1 ∈ Set.Icc (-(n : ℤ)) n ∧ x.1.2 ∈ Set.Icc (-(n : ℤ)) n
    exact ⟨hx, hy⟩⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (by simpa [f] using congrArg Subtype.val h))

private theorem isGeodesic_iff_cost_le_all {ω : Config} {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    IsGeodesic ω p ↔ ∀ q : grid.Walk u v, walkCost ω p ≤ walkCost ω q := by
  let : Nonempty (grid.Walk u v) := ⟨p⟩
  unfold IsGeodesic passageTime
  constructor
  · intro hp q
    rw [hp]
    exact ciInf_le (OrderBot.bddBelow _) q
  · intro hp
    apply le_antisymm
    · exact le_ciInf hp
    · exact ciInf_le (OrderBot.bddBelow _) p

private theorem continuous_packingPath {j n : ℕ} (i : Fin j) (k : ℕ) :
    Continuous fun c : PackingCode j n => packingPath c i k := by
  induction k with
  | zero =>
      exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  | succ k ih =>
      change Continuous fun c : PackingCode j n => packingPath c i k + packingStep (c.2 i k)
      refine ih.add ?_
      exact (continuous_of_discreteTopology : Continuous packingStep).comp
        ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd))

private def packingCodeEdge {j n : ℕ} (c : PackingCode j n) (i : Fin j) (k : ℕ) : Edge :=
  ⟨s(packingPath c i k, packingPath c i (k + 1)), packingPath_adj c i k⟩

private theorem packingCodeEdge_eventually_eq {j n : ℕ} (i : Fin j) (k : ℕ)
    (c : PackingCode j n) :
    ∀ᶠ c' : PackingCode j n in 𝓝 c, packingCodeEdge c' i k = packingCodeEdge c i k := by
  have hp : Continuous fun c' : PackingCode j n =>
      (packingPath c' i k, c'.2 i k) :=
    (continuous_packingPath i k).prodMk
      ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd))
  have hp_at := hp.continuousAt (x:=c)
  have hset : ({(packingPath c i k, c.2 i k)} : Set ((ℤ × ℤ) × Fin 4)) ∈
      𝓝 (packingPath c i k, c.2 i k) :=
    (isOpen_discrete _).mem_nhds (by simp)
  have hloc := hp_at.eventually_mem hset
  filter_upwards [hloc] with c' hc'
  have hc' := Set.mem_singleton_iff.mp hc'
  have h₁ := congrArg Prod.fst hc'
  have h₂ := congrArg Prod.snd hc'
  have hpath : packingPath c' i k = packingPath c i k := by simpa using h₁
  have hdir : c'.2 i k = c.2 i k := by simpa using h₂
  have hnext : packingPath c' i (k + 1) = packingPath c i (k + 1) := by
    simp only [packingPath]
    rw [hpath, hdir]
  apply Subtype.ext
  change s(packingPath c' i k, packingPath c' i (k + 1)) =
    s(packingPath c i k, packingPath c i (k + 1))
  rw [hpath, hnext]

private theorem continuous_config_eval_of_locallyConstantIndex {α : Type*}
    [TopologicalSpace α] (e : α → Edge)
    (he : ∀ a, ∀ᶠ a' : α in 𝓝 a, e a' = e a) :
    Continuous fun p : Config × α => p.1 (e p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hidx : ∀ᶠ q : Config × α in 𝓝 p, e q.2 = e p.2 :=
    (continuous_snd.continuousAt.eventually (he p.2))
  have heq : (fun q : Config × α => q.1 (e q.2)) =ᶠ[𝓝 p]
      (fun q => q.1 (e p.2)) := by
    filter_upwards [hidx] with q hq
    simp [hq]
  have hfixed : Continuous fun q : Config × α => q.1 (e p.2) :=
    (continuous_apply (e p.2)).comp continuous_fst
  exact Filter.Tendsto.congr' heq.symm hfixed.continuousAt

private def packingCodeCost {j n : ℕ} (ω : Config) (c : PackingCode j n)
    (i : Fin j) (a : ℕ) : ℕ → ℝ≥0
  | 0 => 0
  | k + 1 => packingCodeCost ω c i a k + ω (packingCodeEdge c i (a + k))

private theorem continuous_packingCodeCost {j n : ℕ} (i : Fin j) (a k : ℕ) :
    Continuous fun p : Config × PackingCode j n => packingCodeCost p.1 p.2 i a k := by
  induction k with
  | zero =>
      change Continuous fun _ : Config × PackingCode j n => (0 : ℝ≥0)
      exact continuous_const
  | succ k ih =>
      change Continuous fun p : Config × PackingCode j n =>
        packingCodeCost p.1 p.2 i a k + p.1 (packingCodeEdge p.2 i (a + k))
      refine ih.add ?_
      exact continuous_config_eval_of_locallyConstantIndex
        (fun c : PackingCode j n => packingCodeEdge c i (a + k))
        (packingCodeEdge_eventually_eq i (a + k))

private theorem packingCodeCost_eq_segmentCost {j n : ℕ} (ω : Config)
    (c : PackingCode j n) (i : Fin j) (a k : ℕ) :
    packingCodeCost ω c i a k =
      walkCost ω (raySegment (packingPath c i) (packingPath_adj c i) a k) := by
  induction k with
  | zero => simp [packingCodeCost, raySegment, walkCost]
  | succ k ih =>
      rw [packingCodeCost, raySegment, SimpleGraph.Walk.concat_eq_append,
        Glue.walkCost_append, ih]
      simp [packingCodeEdge, walkCost, Nat.add_assoc]

private def packingCodeValid {j n : ℕ} (p : Config × PackingCode j n) : Prop :=
  (∀ i a b, a = b ∨ packingPath p.2 i a ≠ packingPath p.2 i b) ∧
  (∀ i r a b, i = r ∨ packingPath p.2 i a ≠ packingPath p.2 r b) ∧
  (∀ i a k u v (q : grid.Walk u v),
    packingPath p.2 i a ≠ u ∨ packingPath p.2 i (a + k) ≠ v ∨
      packingCodeCost p.1 p.2 i a k ≤ walkCost p.1 q)

private theorem continuous_walkCost {u v : ℤ × ℤ} (q : grid.Walk u v) :
    Continuous fun ω : Config => walkCost ω q := by
  induction q with
  | nil =>
      change Continuous fun _ : Config => (0 : ℝ≥0)
      exact continuous_const
  | @cons u v w h q ih =>
      have heq : (fun ω : Config => walkCost ω (SimpleGraph.Walk.cons h q)) =
          fun ω => ω ⟨s(u, v), h⟩ + walkCost ω q := by
        funext ω
        exact Glue.walkCost_cons ω h q
      rw [heq]
      exact (continuous_apply _).add ih

private theorem isClosed_packingCodeValid {j n : ℕ} :
    IsClosed {p : Config × PackingCode j n | packingCodeValid p} := by
  have hsimple : IsClosed {p : Config × PackingCode j n |
      ∀ i a b, a = b ∨ packingPath p.2 i a ≠ packingPath p.2 i b} := by
    rw [show {p : Config × PackingCode j n |
        ∀ i a b, a = b ∨ packingPath p.2 i a ≠ packingPath p.2 i b} =
        ⋂ i : Fin j, ⋂ a : ℕ, ⋂ b : ℕ,
          {p : Config × PackingCode j n | a = b ∨ packingPath p.2 i a ≠ packingPath p.2 i b} by
      ext p
      simp]
    exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => by
      by_cases h : a = b
      · simp [h]
      · simp only [h, false_or]
        change IsClosed (((fun p : Config × PackingCode j n =>
          (packingPath p.2 i a, packingPath p.2 i b)) ⁻¹'
            {z : (ℤ × ℤ) × (ℤ × ℤ) | z.1 ≠ z.2}))
        exact IsClosed.preimage
          (((continuous_packingPath i a).comp continuous_snd).prodMk
            ((continuous_packingPath i b).comp continuous_snd))
          (isClosed_discrete {z : (ℤ × ℤ) × (ℤ × ℤ) | z.1 ≠ z.2})
  have hdisj : IsClosed {p : Config × PackingCode j n |
      ∀ i r a b, i = r ∨ packingPath p.2 i a ≠ packingPath p.2 r b} := by
    rw [show {p : Config × PackingCode j n |
        ∀ i r a b, i = r ∨ packingPath p.2 i a ≠ packingPath p.2 r b} =
        ⋂ i : Fin j, ⋂ r : Fin j, ⋂ a : ℕ, ⋂ b : ℕ,
          {p : Config × PackingCode j n | i = r ∨
            packingPath p.2 i a ≠ packingPath p.2 r b} by
      ext p
      simp]
    exact isClosed_iInter fun i => isClosed_iInter fun r => isClosed_iInter fun a =>
      isClosed_iInter fun b => by
        by_cases h : i = r
        · simp [h]
        · simp only [h, false_or]
          change IsClosed (((fun p : Config × PackingCode j n =>
            (packingPath p.2 i a, packingPath p.2 r b)) ⁻¹'
              {z : (ℤ × ℤ) × (ℤ × ℤ) | z.1 ≠ z.2}))
          exact IsClosed.preimage
            (((continuous_packingPath i a).comp continuous_snd).prodMk
              ((continuous_packingPath r b).comp continuous_snd))
            (isClosed_discrete {z : (ℤ × ℤ) × (ℤ × ℤ) | z.1 ≠ z.2})
  have hgeo : IsClosed {p : Config × PackingCode j n |
      ∀ i a k u v (q : grid.Walk u v),
        packingPath p.2 i a ≠ u ∨ packingPath p.2 i (a + k) ≠ v ∨
          packingCodeCost p.1 p.2 i a k ≤ walkCost p.1 q} := by
    rw [show {p : Config × PackingCode j n |
        ∀ i a k u v (q : grid.Walk u v),
          packingPath p.2 i a ≠ u ∨ packingPath p.2 i (a + k) ≠ v ∨
            packingCodeCost p.1 p.2 i a k ≤ walkCost p.1 q} =
        ⋂ i : Fin j, ⋂ a : ℕ, ⋂ k : ℕ, ⋂ u : ℤ × ℤ, ⋂ v : ℤ × ℤ,
          ⋂ q : grid.Walk u v,
            {p : Config × PackingCode j n |
              packingPath p.2 i a ≠ u ∨ packingPath p.2 i (a + k) ≠ v ∨
                packingCodeCost p.1 p.2 i a k ≤ walkCost p.1 q} by
      ext p
      simp]
    exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun k =>
      isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun q => by
        have hstart : IsClosed {p : Config × PackingCode j n | packingPath p.2 i a ≠ u} := by
          change IsClosed ((fun p : Config × PackingCode j n => packingPath p.2 i a) ⁻¹'
            {x : ℤ × ℤ | x ≠ u})
          exact IsClosed.preimage ((continuous_packingPath i a).comp continuous_snd)
            (isClosed_discrete {x : ℤ × ℤ | x ≠ u})
        have hend : IsClosed {p : Config × PackingCode j n |
            packingPath p.2 i (a + k) ≠ v} := by
          change IsClosed ((fun p : Config × PackingCode j n => packingPath p.2 i (a + k)) ⁻¹'
            {x : ℤ × ℤ | x ≠ v})
          exact IsClosed.preimage ((continuous_packingPath i (a + k)).comp continuous_snd)
            (isClosed_discrete {x : ℤ × ℤ | x ≠ v})
        have hcost : IsClosed {p : Config × PackingCode j n |
            packingCodeCost p.1 p.2 i a k ≤ walkCost p.1 q} :=
          isClosed_le (continuous_packingCodeCost i a k)
            ((continuous_walkCost q).comp continuous_fst)
        simpa only [Set.ofPred_or] using hstart.union (hend.union hcost)
  have hrel : {p : Config × PackingCode j n | packingCodeValid p} =
      {p | ∀ i a b, a = b ∨ packingPath p.2 i a ≠ packingPath p.2 i b} ∩
        ({p | ∀ i r a b, i = r ∨ packingPath p.2 i a ≠ packingPath p.2 r b} ∩
          {p | ∀ i a k u v (q : grid.Walk u v),
            packingPath p.2 i a ≠ u ∨ packingPath p.2 i (a + k) ≠ v ∨
              packingCodeCost p.1 p.2 i a k ≤ walkCost p.1 q}) := by
    ext p
    simp [packingCodeValid]
  rw [hrel]
  exact hsimple.inter (hdisj.inter hgeo)

private theorem packingCodeValid_iff_witness {j n : ℕ} (ω : Config) :
    (∃ g : Fin j → ℕ → ℤ × ℤ,
      (∀ i, g i ∈ rays ω (g i 0) ∧ Function.Injective (g i) ∧
        max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ)) ∧
        Pairwise fun i r => Disjoint (range (g i)) (range (g r))) ↔
    ∃ c : PackingCode j n, packingCodeValid (ω, c) := by
  constructor
  · rintro ⟨g, hg, hdisj⟩
    classical
    choose hadj hmin using fun i => (hg i).1.2
    have hadj' : ∀ i k, grid.Adj (g i k) (g i (k + 1)) := fun i k => hadj i k
    have hexists : ∀ i k, ∃ d : Fin 4, g i (k + 1) = g i k + packingStep d := by
      intro i k
      obtain ⟨d, hd⟩ := exists_step_of_adj (hadj' i k)
      exact ⟨d, hd⟩
    choose d hd using hexists
    let c : PackingCode j n :=
      (fun i => ⟨g i 0, (hg i).2.2⟩, d)
    have hpath : ∀ i k, packingPath c i k = g i k := by
      intro i k
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [packingPath]
          rw [ih, hd i k]
    have hcost : ∀ i a k, packingCodeCost ω c i a k =
        walkCost ω (raySegment (g i) (hadj' i) a k) := by
      intro i a m
      induction m with
      | zero => simp [packingCodeCost, raySegment, walkCost]
      | succ m ihm =>
          rw [packingCodeCost, raySegment, SimpleGraph.Walk.concat_eq_append,
            Glue.walkCost_append, ihm]
          have hedge : packingCodeEdge c i (a + m) =
              ⟨s(g i (a + m), g i (a + m + 1)), hadj' i (a + m)⟩ := by
            apply Subtype.ext
            simp only [packingCodeEdge]
            rw [hpath i (a + m), hpath i (a + m + 1)]
          rw [Glue.walkCost_cons]
          simp [walkCost, hedge, Nat.add_assoc]
    refine ⟨c, ?_⟩
    simp only [packingCodeValid]
    refine ⟨?_, ?_, ?_⟩
    · intro i a b
      by_cases hab : a = b
      · exact Or.inl hab
      · right
        rw [hpath, hpath]
        exact fun heq => hab ((hg i).2.1 heq)
    · intro i r a b
      by_cases hir : i = r
      · exact Or.inl hir
      · right
        rw [hpath, hpath]
        intro heq
        have hnot := Set.disjoint_left.mp (hdisj hir) ⟨a, rfl⟩
        exact hnot ⟨b, heq.symm⟩
    · intro i a k u v q
      by_cases hu : g i a = u
      · by_cases hv : g i (a + k) = v
        · right
          right
          subst u
          subst v
          have hq := (isGeodesic_iff_cost_le_all
            (raySegment (g i) (hadj' i) a k)).1 (hmin i a k) q
          rw [hcost i a k]
          exact hq
        · right
          left
          simpa [hpath] using hv
      · left
        simpa [hpath] using hu

  · rintro ⟨c, hc⟩
    simp only [packingCodeValid] at hc
    rcases hc with ⟨hsimple, hdisj, hgeo⟩
    let g : Fin j → ℕ → ℤ × ℤ := fun i => packingPath c i
    refine ⟨g, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨rfl, ?_⟩
        refine ⟨packingPath_adj c i, ?_⟩
        intro a k
        apply (isGeodesic_iff_cost_le_all
          (raySegment (packingPath c i) (packingPath_adj c i) a k)).2
        intro q
        have h := hgeo i a k (packingPath c i a) (packingPath c i (a + k)) q
        rcases h with hbad | hbad | hcost
        · exact False.elim (hbad rfl)
        · exact False.elim (hbad rfl)
        · simpa [packingCodeCost_eq_segmentCost] using hcost
      · intro a b hab
        rcases hsimple i a b with hab' | hne
        · exact hab'
        · exact False.elim (hne hab)
      · exact (c.1 i).2
    · intro i r hir
      rw [Set.disjoint_left]
      intro x hxi
      rcases hxi with ⟨a, rfl⟩
      intro hxr
      rcases hxr with ⟨b, hxb⟩
      rcases hdisj i r a b with heq | hneq
      · exact hir heq
      · exact hneq hxb.symm

private theorem measurableSet_rayPacking_ge (n j : ℕ) :
    MeasurableSet {ω : Config | j ≤ rayPacking ω n} := by
  classical
  let : Finite (PackingRoot n) := finite_packingRoot n
  let : CompactSpace (PackingRoot n) := Finite.compactSpace
  let : CompactSpace (Fin j → PackingRoot n) := Pi.compactSpace
  let : CompactSpace (Fin j → ℕ → Fin 4) := Pi.compactSpace
  let : CompactSpace (PackingCode j n) := inferInstance
  have himage : {ω : Config | j ≤ rayPacking ω n} =
      Prod.fst '' {p : Config × PackingCode j n | packingCodeValid p} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨g, hg, hd⟩ := exists_rayPacking ω n
      let f : Fin j → Fin (rayPacking ω n) := fun i =>
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt hω⟩
      let g' : Fin j → ℕ → ℤ × ℤ := fun i => g (f i)
      have hf : Function.Injective f := by
        intro i r h
        apply Fin.ext
        exact congrArg (fun z : Fin (rayPacking ω n) => z.val) h
      have hp : ∀ i, g' i ∈ rays ω (g' i 0) ∧ Function.Injective (g' i) ∧
          max |(g' i 0).1| |(g' i 0).2| ≤ (n : ℤ) := by
        intro i
        exact hg (f i)
      have hd' : Pairwise fun i r => Disjoint (range (g' i)) (range (g' r)) :=
        fun i r hir => hd (fun heq => hir (hf heq))
      obtain ⟨c, hc⟩ := (packingCodeValid_iff_witness (j:=j) (n:=n) ω).1 ⟨g', hp, hd'⟩
      exact ⟨(ω, c), hc, rfl⟩
    · rintro ⟨⟨ω, c⟩, hc, rfl⟩
      obtain ⟨g, hg, hd⟩ := (packingCodeValid_iff_witness (j:=j) (n:=n) ω).2 ⟨c, hc⟩
      exact le_rayPacking (n:=n) g hg hd
  have hproj : IsClosed (Prod.fst '' {p : Config × PackingCode j n | packingCodeValid p}) :=
    (isClosedMap_fst_of_compactSpace (X:=Config) (Y:=PackingCode j n))
      {p : Config × PackingCode j n | packingCodeValid p} isClosed_packingCodeValid
  rw [himage]
  exact hproj.measurableSet

/-- The disjoint-ray packing number in a fixed box is measurable. -/
theorem measurable_rayPacking (n : ℕ) : Measurable fun ω => rayPacking ω n := by
  apply measurable_to_countable'
  intro j
  change MeasurableSet {ω : Config | rayPacking ω n = j}
  have heq : {ω : Config | rayPacking ω n = j} =
      {ω | j ≤ rayPacking ω n} ∩ {ω | ¬ j + 1 ≤ rayPacking ω n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, not_le]
    omega
  rw [heq]
  exact (measurableSet_rayPacking_ge n j).inter (measurableSet_rayPacking_ge n (j + 1)).compl

end AhlbergHoffman.A2.PartC
