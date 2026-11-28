/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.A2.PartC.RootedGapAux.Selection
public import Mathlib.Tactic.FinCases

/-! # Compact codes for rooted geodesic rays -/

@[expose] public section

open Set Topology
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartC.RootedGapAux

def stepVector (d : Fin 4) : ℤ × ℤ := Planar.unitVec d

def codedPath (c : ℕ → Fin 4) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => codedPath c k + stepVector (c k)

theorem codedPath_adj (c : ℕ → Fin 4) (k : ℕ) :
    grid.Adj (codedPath c k) (codedPath c (k + 1)) := by
  rw [Glue.grid_eq_squareLattice]
  apply Planar.adj_iff_exists_unitVec.mpr
  refine ⟨c k, ?_⟩
  change codedPath c k + Planar.unitVec (c k) =
    codedPath c k + Planar.unitVec (c k)
  rfl

theorem continuous_codedPath (k : ℕ) :
    Continuous fun c : ℕ → Fin 4 => codedPath c k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
      change Continuous fun c : ℕ → Fin 4 => codedPath c k + stepVector (c k)
      exact ih.add ((continuous_of_discreteTopology : Continuous stepVector).comp
        (continuous_apply k))

def codedEdge (c : ℕ → Fin 4) (k : ℕ) : Edge :=
  ⟨s(codedPath c k, codedPath c (k + 1)), codedPath_adj c k⟩

private theorem codedEdge_eventually_eq (k : ℕ) (c : ℕ → Fin 4) :
    ∀ᶠ c' : ℕ → Fin 4 in 𝓝 c, codedEdge c' k = codedEdge c k := by
  have hp : Continuous fun c' : ℕ → Fin 4 => (codedPath c' k, c' k) :=
    (continuous_codedPath k).prodMk (continuous_apply k)
  have hloc := hp.continuousAt.eventually_mem
    ((isOpen_discrete _).mem_nhds (by simp : (codedPath c k, c k) ∈ {(codedPath c k, c k)}))
  filter_upwards [hloc] with c' hc'
  have he := Set.mem_singleton_iff.mp hc'
  apply Subtype.ext
  change s(codedPath c' k, codedPath c' (k + 1)) =
    s(codedPath c k, codedPath c (k + 1))
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have hpath : codedPath c' k = codedPath c k := by simpa using h₁
  have hdir : c' k = c k := by simpa using h₂
  have hnext : codedPath c' (k + 1) = codedPath c (k + 1) := by
    change codedPath c' k + stepVector (c' k) =
      codedPath c k + stepVector (c k)
    rw [hpath, hdir]
  rw [hpath, hnext]

private theorem continuous_config_eval_of_locallyConstantIndex {α : Type*}
    [TopologicalSpace α] (e : α → Edge)
    (he : ∀ a, ∀ᶠ a' : α in 𝓝 a, e a' = e a) :
    Continuous fun p : Config × α => p.1 (e p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hidx : ∀ᶠ q : Config × α in 𝓝 p, e q.2 = e p.2 :=
    continuous_snd.continuousAt.eventually (he p.2)
  have heq : (fun q : Config × α => q.1 (e q.2)) =ᶠ[𝓝 p]
      fun q => q.1 (e p.2) := by
    filter_upwards [hidx] with q hq
    simp [hq]
  have hfixed : Continuous fun q : Config × α => q.1 (e p.2) :=
    (continuous_apply (e p.2)).comp continuous_fst
  exact Filter.Tendsto.congr' heq.symm hfixed.continuousAt

noncomputable def codedCost (ω : Config) (c : ℕ → Fin 4) (i : ℕ) :
    ℕ → ℝ≥0
  | 0 => 0
  | n + 1 => codedCost ω c i n + ω (codedEdge c (i + n))

private theorem continuous_codedCost (i n : ℕ) :
    Continuous fun p : Config × (ℕ → Fin 4) => codedCost p.1 p.2 i n := by
  induction n with
  | zero =>
      change Continuous fun _ : Config × (ℕ → Fin 4) => (0 : ℝ≥0)
      exact continuous_const
  | succ n ih =>
      change Continuous fun p : Config × (ℕ → Fin 4) =>
        codedCost p.1 p.2 i n + p.1 (codedEdge p.2 (i + n))
      refine ih.add ?_
      exact continuous_config_eval_of_locallyConstantIndex
        (fun c : ℕ → Fin 4 => codedEdge c (i + n))
        (codedEdge_eventually_eq (i + n))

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

def codedRayRelation (p : Config × (ℕ → Fin 4)) : Prop :=
  ∀ i n u v (q : grid.Walk u v),
    codedPath p.2 i ≠ u ∨ codedPath p.2 (i + n) ≠ v ∨
      codedCost p.1 p.2 i n ≤ walkCost p.1 q

theorem isClosed_codedRayRelation :
    IsClosed {p : Config × (ℕ → Fin 4) | codedRayRelation p} := by
  rw [show {p : Config × (ℕ → Fin 4) | codedRayRelation p} =
      ⋂ i : ℕ, ⋂ n : ℕ, ⋂ u : ℤ × ℤ, ⋂ v : ℤ × ℤ, ⋂ q : grid.Walk u v,
        {p : Config × (ℕ → Fin 4) | codedPath p.2 i ≠ u ∨
          codedPath p.2 (i + n) ≠ v ∨ codedCost p.1 p.2 i n ≤ walkCost p.1 q} by
    ext p
    simp [codedRayRelation]]
  exact isClosed_iInter fun i => isClosed_iInter fun n => isClosed_iInter fun u =>
    isClosed_iInter fun v => isClosed_iInter fun q => by
      have hstart : IsClosed {p : Config × (ℕ → Fin 4) | codedPath p.2 i ≠ u} := by
        change IsClosed ((fun p : Config × (ℕ → Fin 4) => codedPath p.2 i) ⁻¹'
          {x : ℤ × ℤ | x ≠ u})
        exact IsClosed.preimage ((continuous_codedPath i).comp continuous_snd)
          (isClosed_discrete _)
      have hend : IsClosed {p : Config × (ℕ → Fin 4) |
          codedPath p.2 (i + n) ≠ v} := by
        change IsClosed ((fun p : Config × (ℕ → Fin 4) => codedPath p.2 (i + n)) ⁻¹'
          {x : ℤ × ℤ | x ≠ v})
        exact IsClosed.preimage ((continuous_codedPath (i + n)).comp continuous_snd)
          (isClosed_discrete _)
      have hcost : IsClosed {p : Config × (ℕ → Fin 4) |
          codedCost p.1 p.2 i n ≤ walkCost p.1 q} :=
        isClosed_le (continuous_codedCost i n)
          ((continuous_walkCost q).comp continuous_fst)
      simpa only [Set.ofPred_or] using hstart.union (hend.union hcost)

private theorem codedCost_eq_raySegment (ω : Config) (c : ℕ → Fin 4) (i n : ℕ) :
    codedCost ω c i n =
      walkCost ω (raySegment (codedPath c) (codedPath_adj c) i n) := by
  induction n with
  | zero => simp [codedCost, raySegment, walkCost]
  | succ n ih =>
      rw [codedCost, raySegment, SimpleGraph.Walk.concat_eq_append,
        Glue.walkCost_append, ih]
      have hedge : codedEdge c (i + n) =
          ⟨s(codedPath c (i + n), codedPath c (i + n + 1)), codedPath_adj c (i + n)⟩ := rfl
      rw [Glue.walkCost_cons]
      simp [walkCost, hedge, Nat.add_assoc]

theorem codedRayRelation_iff {ω : Config} {c : ℕ → Fin 4} :
    codedRayRelation (ω, c) ↔ IsRay ω (codedPath c) := by
  constructor
  · intro h
    refine ⟨codedPath_adj c, ?_⟩
    intro i n
    apply (isGeodesic_iff_cost_le_all
      (raySegment (codedPath c) (codedPath_adj c) i n)).2
    intro q
    have hq := h i n (codedPath c i) (codedPath c (i + n)) q
    rcases hq with hbad | hbad | hcost
    · exact False.elim (hbad rfl)
    · exact False.elim (hbad rfl)
    · simpa [codedCost_eq_raySegment] using hcost
  · rintro ⟨hadj, hgeo⟩ i n u v q
    by_cases hu : codedPath c i = u
    · by_cases hv : codedPath c (i + n) = v
      · subst u v
        right
        right
        have hq := (isGeodesic_iff_cost_le_all
          (raySegment (codedPath c) (codedPath_adj c) i n)).1 (hgeo i n) q
        simpa [codedCost_eq_raySegment] using hq
      · exact Or.inr (Or.inl hv)
    · exact Or.inl hu

private def taggedPathCode (c : ℕ → Fin 4) : ℕ → Fin 5
  | 0 => 0
  | k + 1 => Fin.castLE (by omega) (c k)

private def untaggedDigit (d : Fin 5) : Fin 4 :=
  ⟨d.val % 4, Nat.mod_lt _ (by omega)⟩

private def untaggedPathCode (c : ℕ → Fin 5) : ℕ → Fin 4 :=
  fun k => untaggedDigit (c (k + 1))

private theorem untag_taggedPathCode (c : ℕ → Fin 4) :
    untaggedPathCode (taggedPathCode c) = c := by
  funext k
  apply Fin.ext
  simp [untaggedPathCode, untaggedDigit, taggedPathCode]

private def taggedClosedRelation {X : Type*} (R : X → (ℕ → Fin 4) → Prop)
    (p : X × (ℕ → Fin 5)) : Prop :=
  (p.2 0 = 0 ∧ R p.1 (untaggedPathCode p.2)) ∨ p.2 = fun _ => 4

private theorem isClosed_taggedClosedRelation {X : Type*} [TopologicalSpace X]
    (R : X → (ℕ → Fin 4) → Prop)
    (hR : IsClosed {p : X × (ℕ → Fin 4) | R p.1 p.2}) :
    IsClosed {p : X × (ℕ → Fin 5) | taggedClosedRelation R p} := by
  have hzero : IsClosed {p : X × (ℕ → Fin 5) | p.2 0 = (0 : Fin 5)} := by
    change IsClosed ((fun p : X × (ℕ → Fin 5) => p.2 0) ⁻¹' {(0 : Fin 5)})
    exact IsClosed.preimage ((continuous_apply 0).comp continuous_snd) (isClosed_discrete _)
  have hR' : IsClosed {p : X × (ℕ → Fin 5) |
      R p.1 (untaggedPathCode p.2)} := by
    have hc : Continuous fun p : X × (ℕ → Fin 5) =>
        (p.1, untaggedPathCode p.2) := by
      refine continuous_fst.prodMk ?_
      rw [continuous_pi_iff]
      intro k
      exact (continuous_of_discreteTopology : Continuous untaggedDigit).comp
        ((continuous_apply (k + 1)).comp continuous_snd)
    have heq : {p : X × (ℕ → Fin 5) | R p.1 (untaggedPathCode p.2)} =
        (fun p : X × (ℕ → Fin 5) => (p.1, untaggedPathCode p.2)) ⁻¹'
          {q : X × (ℕ → Fin 4) | R q.1 q.2} := rfl
    rw [heq]
    exact hR.preimage hc
  have hfb : IsClosed {p : X × (ℕ → Fin 5) | p.2 = fun _ => (4 : Fin 5)} := by
    change IsClosed ((fun p : X × (ℕ → Fin 5) => p.2) ⁻¹' {fun _ => (4 : Fin 5)})
    exact IsClosed.preimage continuous_snd isClosed_singleton
  have hleft : IsClosed {p : X × (ℕ → Fin 5) |
      p.2 0 = 0 ∧ R p.1 (untaggedPathCode p.2)} := by
    exact hzero.inter hR'
  rw [show {p : X × (ℕ → Fin 5) | taggedClosedRelation R p} =
      {p | p.2 0 = 0 ∧ R p.1 (untaggedPathCode p.2)} ∪
        {p | p.2 = fun _ => (4 : Fin 5)} by
    ext p
    simp [taggedClosedRelation]]
  exact hleft.union hfb

/-- A measurable choice from closed subsets of the compact step-code space, defined even when a
fiber is empty. On nonempty fibers it belongs to the closed subset. -/
theorem exists_measurable_closedRayCodeChoice {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : X → (ℕ → Fin 4) → Prop)
    (hR : IsClosed {p : X × (ℕ → Fin 4) | R p.1 p.2}) :
    ∃ f : X → ℕ → Fin 4,
      (∀ k, Measurable fun x => f x k) ∧
      ∀ x, (∃ c, R x c) → R x (f x) := by
  let S : X → (ℕ → Fin 5) → Prop := fun x c => taggedClosedRelation R (x, c)
  have hS : IsClosed {p : X × (ℕ → Fin 5) | S p.1 p.2} :=
    isClosed_taggedClosedRelation R hR
  have hSne : ∀ x, ∃ c, S x c := fun x =>
    ⟨fun _ => 4, Or.inr rfl⟩
  obtain ⟨g, hgm, hmin, hmem⟩ :=
    exists_measurable_closedChoice S hS hSne
  refine ⟨fun x => untaggedPathCode (g x), ?_, ?_⟩
  · intro k
    exact (Measurable.of_discrete (f := untaggedDigit)).comp (hgm (k + 1))
  · intro x hx
    obtain ⟨c, hc⟩ := hx
    have htag : S x (taggedPathCode c) := by
      change taggedClosedRelation R (x, taggedPathCode c)
      left
      constructor
      · rfl
      · rw [untag_taggedPathCode]
        exact hc
    have hle := hmin x (taggedPathCode c) htag
    have hzero : g x 0 = (0 : Fin 5) := by
      apply Fin.ext
      have hv := Fin.le_def.mp hle
      simp [taggedPathCode] at hv
      omega
    have hmem' : taggedClosedRelation R (x, g x) := hmem x
    rcases hmem' with hgood | hbad
    · exact hgood.2
    · have := congrFun hbad 0
      have hfour : g x 0 = (4 : Fin 5) := by simpa using this
      rw [hzero] at hfour
      have : (0 : Fin 5) = 4 := hfour
      norm_num at this

end AhlbergHoffman.A2.PartC.RootedGapAux
