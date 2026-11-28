/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Counting
public import AhlbergHoffman.A2.Core.Stationary
public import AhlbergHoffman.Infra.WeakLimit
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Instances.Discrete

/-! # Compact directed-edge records for the packing limit -/

@[expose] public section

open Set SimpleGraph MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Packing

abbrev Field := (Vertex × Fin 4) → Bool

abbrev State := Config × Field

noncomputable def translate (z : Vertex) (ξ : State) : State :=
  (R418.envAct z ξ.1, fun p => ξ.2 (p.1 + z, p.2))

theorem continuous_translate (z : Vertex) : Continuous (translate z) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro e
    change Continuous fun ξ : State => Shape.shift z ξ.1 e
    simp only [Shape.shift_apply_apply]
    exact (continuous_apply (Bridge.edgeShift z e)).comp continuous_fst
  · exact continuous_pi fun p => (continuous_apply (p.1 + z, p.2)).comp continuous_snd

theorem translate_zero (ξ : State) : translate 0 ξ = ξ := by
  apply Prod.ext
  · exact Shape.shift_zero ξ.1
  · funext p
    simp only [translate, add_zero]

theorem translate_add (z w : Vertex) (ξ : State) :
    translate (z + w) ξ = translate z (translate w ξ) := by
  apply Prod.ext
  · change Shape.shift (z + w) ξ.1 = Shape.shift z (Shape.shift w ξ.1)
    rw [Shape.shift_shift, add_comm w z]
  · funext p
    simp only [translate, add_assoc]

def outgoing (f : Field) (x : Vertex) : Fin 4 → Bool := fun k => f (x, k)

def incoming (f : Field) (x : Vertex) : Fin 4 → Bool := fun k => f (x - Planar.unitVec k, k)

def occupied (f : Field) : Set Vertex := {x | ∃ k, outgoing f x k = true}

def displacement (f : Field) (x : Vertex) : Vertex :=
  ∑ k : Fin 4, if f (x, k) then Planar.unitVec k else 0

def OutUnique (f : Field) (x : Vertex) : Prop :=
  ∀ k l, outgoing f x k = true → outgoing f x l = true → k = l

def InUnique (f : Field) (x : Vertex) : Prop :=
  ∀ k l, incoming f x k = true → incoming f x l = true → k = l

def Balanced (f : Field) (x : Vertex) : Prop :=
  (∃ k, outgoing f x k = true) ↔ ∃ k, incoming f x k = true

theorem continuous_outgoing (x : Vertex) : Continuous fun ξ : State => outgoing ξ.2 x :=
  continuous_pi fun k => (continuous_apply (x, k)).comp continuous_snd

theorem continuous_incoming (x : Vertex) : Continuous fun ξ : State => incoming ξ.2 x :=
  continuous_pi fun k => (continuous_apply (x - Planar.unitVec k, k)).comp continuous_snd

theorem isClopen_local (x : Vertex)
    (R : (Fin 4 → Bool) × (Fin 4 → Bool) → Prop) :
    IsClopen {ξ : State | R (outgoing ξ.2 x, incoming ξ.2 x)} :=
  (isClopen_discrete _).preimage ((continuous_outgoing x).prodMk (continuous_incoming x))

theorem isClopen_occupied (x : Vertex) : IsClopen {ξ : State | x ∈ occupied ξ.2} :=
  isClopen_local x fun p => ∃ k, p.1 k = true

theorem isClopen_outUnique (x : Vertex) : IsClopen {ξ : State | OutUnique ξ.2 x} :=
  isClopen_local x fun p => ∀ k l, p.1 k = true → p.1 l = true → k = l

theorem isClopen_inUnique (x : Vertex) : IsClopen {ξ : State | InUnique ξ.2 x} :=
  isClopen_local x fun p => ∀ k l, p.2 k = true → p.2 l = true → k = l

theorem isClopen_balanced (x : Vertex) : IsClopen {ξ : State | Balanced ξ.2 x} :=
  isClopen_local x fun p => ((∃ k, p.1 k = true) ↔ ∃ k, p.2 k = true)

theorem measurable_displacement (x : Vertex) :
    Measurable fun ξ : State => displacement ξ.2 x := by
  unfold displacement
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.ite
    (measurableSet_eq_fun ((measurable_pi_apply (x, k)).comp measurable_snd) measurable_const)
    measurable_const

theorem occupied_translate (z x : Vertex) (ξ : State) :
    x ∈ occupied (translate z ξ).2 ↔ x + z ∈ occupied ξ.2 := Iff.rfl

theorem displacement_translate (z x : Vertex) (ξ : State) :
    displacement (translate z ξ).2 x = displacement ξ.2 (x + z) := rfl

theorem displacement_eq {f : Field} {x : Vertex} (h : OutUnique f x) {k : Fin 4}
    (hk : f (x, k) = true) : displacement f x = Planar.unitVec k := by
  classical
  unfold displacement
  rw [Finset.sum_eq_single k]
  · simp only [hk, ↓reduceIte]
  · intro l _ hl
    have hn : f (x, l) = false := by
      cases he : f (x, l)
      · rfl
      · exact (hl (h l k he hk)).elim
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
  · intro hn
    exact (hn (Finset.mem_univ k)).elim

def Follows (f : Field) {u v : Vertex} (p : grid.Walk u v) : Prop :=
  ∀ d ∈ p.darts, f (d.fst, Planar.dirIndex (d.snd - d.fst)) = true

theorem isClopen_follows {u v : Vertex} (p : grid.Walk u v) :
    IsClopen {ξ : State | Follows ξ.2 p} := by
  induction p with
  | nil => simpa only [Follows, Walk.darts_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, Set.ofPred_true] using isClopen_univ (X := State)
  | @cons u v w h p ih =>
    have he : {ξ : State | Follows ξ.2 (.cons h p)} =
        {ξ : State | ξ.2 (u, Planar.dirIndex (v - u)) = true} ∩
        {ξ : State | Follows ξ.2 p} := by
      ext ξ
      simp [Follows]
    rw [he]
    exact ((isClopen_discrete {true}).preimage
      ((continuous_apply _).comp continuous_snd)).inter ih

theorem continuous_walkCost {u v : Vertex} (p : grid.Walk u v) :
    Continuous fun ω : Config => walkCost ω p := by
  unfold walkCost
  exact continuous_list_sum _ fun _ _ => continuous_apply _

theorem isClosed_geodesic {u v : Vertex} (p : grid.Walk u v) :
    IsClosed {ω : Config | IsGeodesic ω p} := by
  have he : {ω : Config | IsGeodesic ω p} =
      ⋂ q : grid.Walk u v, {ω : Config | walkCost ω p ≤ walkCost ω q} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hp q
      exact hp ▸ Glue.passageTime_le ω q
    · intro hp
      have : Nonempty (grid.Walk u v) := ⟨p⟩
      exact le_antisymm (le_ciInf hp) (Glue.passageTime_le ω p)
  rw [he]
  exact isClosed_iInter fun q => isClosed_le (continuous_walkCost p) (continuous_walkCost q)

def DirectedGeodesics (ξ : State) : Prop :=
  ∀ u v (p : grid.Walk u v), Follows ξ.2 p → IsGeodesic ξ.1 p

theorem isClosed_follows_imp_geodesic {u v : Vertex} (p : grid.Walk u v) :
    IsClosed {ξ : State | Follows ξ.2 p → IsGeodesic ξ.1 p} := by
  have he : {ξ : State | Follows ξ.2 p → IsGeodesic ξ.1 p} =
      {ξ : State | Follows ξ.2 p}ᶜ ∪ Prod.fst ⁻¹' {ω | IsGeodesic ω p} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, ← imp_iff_not_or]
  rw [he]
  exact (isClopen_follows p).compl.isClosed.union ((isClosed_geodesic p).preimage continuous_fst)

theorem incoming_translate (z x : Vertex) (ξ : State) :
    incoming (translate z ξ).2 x = incoming ξ.2 (x + z) := by
  funext k
  simp only [incoming, translate, sub_add_eq_add_sub]

theorem balanced_translate (z x : Vertex) (ξ : State) :
    Balanced (translate z ξ).2 x ↔ Balanced ξ.2 (x + z) := by
  simp only [Balanced, incoming_translate]
  rfl

theorem outUnique_translate (z x : Vertex) (ξ : State) :
    OutUnique (translate z ξ).2 x ↔ OutUnique ξ.2 (x + z) := Iff.rfl

theorem inUnique_translate (z x : Vertex) (ξ : State) :
    InUnique (translate z ξ).2 x ↔ InUnique ξ.2 (x + z) := by
  simp only [InUnique, incoming_translate]

theorem follows_translate (z : Vertex) (ξ : State) {u v : Vertex} (p : grid.Walk u v) :
    Follows (translate z ξ).2 p ↔
      Follows ξ.2 (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p) := by
  rw [Bridge.walkEquivOfIso_apply]
  simp only [Follows, Walk.darts_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  change (∀ d ∈ p.darts, ξ.2 (d.fst + z, Planar.dirIndex (d.snd - d.fst)) = true) ↔
    ∀ d ∈ p.darts, ξ.2 (d.fst + z, Planar.dirIndex ((d.snd + z) - (d.fst + z))) = true
  simp only [add_sub_add_right_eq_sub]

theorem directedGeodesics_translate (z : Vertex) {ξ : State} (hg : DirectedGeodesics ξ) :
    DirectedGeodesics (translate z ξ) := by
  intro u v p hp
  have hq := hg _ _ _ ((follows_translate z ξ p).1 hp)
  change walkCost (Shape.shift z ξ.1) p = passageTime (Shape.shift z ξ.1) u v
  rw [Shape.shift_apply, Bridge.walkCost_comp_edgeShift, Bridge.passageTime_comp_edgeShift]
  exact hq

end AhlbergHoffman.A2.PartC.Packing
