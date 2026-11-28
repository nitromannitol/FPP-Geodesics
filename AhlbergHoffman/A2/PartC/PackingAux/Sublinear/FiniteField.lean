/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Selection
public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.State

/-! # Directed-edge records of finite disjoint paths -/

@[expose] public section

open Set SimpleGraph MeasureTheory Classical

namespace AhlbergHoffman.A2.PartC.Packing

noncomputable def familyField (f : Family) : Field := by
  classical
  exact fun p => decide (∃ (i : Fin f.1) (j : ℕ), j < (f.2 i).2.2.length ∧
    (f.2 i).2.2.getVert j = p.1 ∧
      (f.2 i).2.2.getVert (j + 1) = p.1 + Planar.unitVec p.2)

theorem familyField_eq_true (f : Family) (x : Vertex) (k : Fin 4) :
    familyField f (x, k) = true ↔ ∃ (i : Fin f.1) (j : ℕ),
      j < (f.2 i).2.2.length ∧ (f.2 i).2.2.getVert j = x ∧
        (f.2 i).2.2.getVert (j + 1) = x + Planar.unitVec k := by
  classical
  simp only [familyField, decide_eq_true_eq]

theorem unitVec_injective : Function.Injective Planar.unitVec :=
  fun _ _ h => by simpa only [Planar.dirIndex_unitVec] using congrArg Planar.dirIndex h

theorem packing_index_eq {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) {i i' : Fin f.1} {j j' : ℕ}
    (he : (f.2 i).2.2.getVert j = (f.2 i').2.2.getVert j') : i = i' := by
  by_contra hn
  exact Set.disjoint_left.1 (hf.2 hn) ((f.2 i).2.2.getVert_mem_support _)
    (show (f.2 i).2.2.getVert j ∈ (f.2 i').2.2.support by
      rw [he]
      exact (f.2 i').2.2.getVert_mem_support _)

theorem familyField_getVert {f : Family} (i : Fin f.1) {j : ℕ}
    (hj : j < (f.2 i).2.2.length) :
    familyField f ((f.2 i).2.2.getVert j,
      Planar.dirIndex ((f.2 i).2.2.getVert (j + 1) - (f.2 i).2.2.getVert j)) = true := by
  apply (familyField_eq_true _ _ _).2
  refine ⟨i, j, hj, rfl, ?_⟩
  rw [Planar.unitVec_dirIndex_sub (Glue.grid_eq_squareLattice ▸
    (f.2 i).2.2.adj_getVert_succ hj)]
  exact (add_sub_cancel _ _).symm

theorem outUnique_familyField {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) (x : Vertex) : OutUnique (familyField f) x := by
  intro k l hk hl
  obtain ⟨i, j, hj, hx, hy⟩ := (familyField_eq_true f x k).1 hk
  obtain ⟨i', j', hj', hx', hy'⟩ := (familyField_eq_true f x l).1 hl
  have hi : i = i' := packing_index_eq hf (hx.trans hx'.symm)
  subst i'
  have hjj : j = j' := (hf.1 i).1.getVert_injOn hj.le hj'.le (hx.trans hx'.symm)
  subst j'
  exact unitVec_injective (add_left_cancel (hy.symm.trans hy'))

theorem inUnique_familyField {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) (x : Vertex) : InUnique (familyField f) x := by
  intro k l hk hl
  obtain ⟨i, j, hj, hx, hy⟩ := (familyField_eq_true f (x - Planar.unitVec k) k).1 hk
  obtain ⟨i', j', hj', hx', hy'⟩ := (familyField_eq_true f (x - Planar.unitVec l) l).1 hl
  simp only [sub_add_cancel] at hy hy'
  have hi : i = i' := packing_index_eq hf (hy.trans hy'.symm)
  subst i'
  have hjj : j = j' := by
    have := (hf.1 i).1.getVert_injOn (by omega : j + 1 ≤ (f.2 i).2.2.length)
      (by omega : j' + 1 ≤ (f.2 i).2.2.length) (hy.trans hy'.symm)
    omega
  subst j'
  exact unitVec_injective (sub_right_inj.mp (hx.symm.trans hx'))

def endpoints (f : Family) : Finset Vertex :=
  (Finset.univ.image fun i : Fin f.1 => (f.2 i).1) ∪
    (Finset.univ.image fun i : Fin f.1 => (f.2 i).2.1)

theorem card_endpoints (f : Family) : (endpoints f).card ≤ 2 * f.1 := by
  calc
    _ ≤ (Finset.univ.image fun i : Fin f.1 => (f.2 i).1).card +
        (Finset.univ.image fun i : Fin f.1 => (f.2 i).2.1).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin f.1)).card + (Finset.univ : Finset (Fin f.1)).card :=
      Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = _ := by simp only [Finset.card_univ, Fintype.card_fin]; omega

theorem balanced_familyField {f : Family} {x : Vertex} (hx : x ∉ endpoints f) :
    Balanced (familyField f) x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, j, hj, hv, -⟩ := (familyField_eq_true f x k).1 hk
    have hj0 : 0 < j := by
      by_contra hn
      have : j = 0 := by omega
      rw [this, Walk.getVert_zero] at hv
      exact hx (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hv⟩))
    let k' := Planar.dirIndex ((f.2 i).2.2.getVert j - (f.2 i).2.2.getVert (j - 1))
    refine ⟨k', (familyField_eq_true _ _ _).2 ⟨i, j - 1, by omega, ?_, ?_⟩⟩
    · dsimp [k']
      rw [Planar.unitVec_dirIndex_sub (Glue.grid_eq_squareLattice ▸
        (show grid.Adj ((f.2 i).2.2.getVert (j - 1)) ((f.2 i).2.2.getVert j) by
          simpa only [show j - 1 + 1 = j by omega] using
            (f.2 i).2.2.adj_getVert_succ (show j - 1 < (f.2 i).2.2.length by omega)))]
      rw [hv]
      abel
    · simp only [sub_add_cancel, show j - 1 + 1 = j by omega, hv]
  · rintro ⟨k, hk⟩
    obtain ⟨i, j, hj, -, hv⟩ := (familyField_eq_true f (x - Planar.unitVec k) k).1 hk
    simp only [sub_add_cancel] at hv
    have hj' : j + 1 < (f.2 i).2.2.length := by
      by_contra hn
      have he : j + 1 = (f.2 i).2.2.length := by omega
      rw [he, Walk.getVert_length] at hv
      exact hx (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hv⟩))
    refine ⟨Planar.dirIndex ((f.2 i).2.2.getVert (j + 1 + 1) - x), ?_⟩
    have hh := familyField_getVert i hj'
    simpa only [hv, outgoing] using hh

theorem occupation_lower_bound {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) (hn : n ≤ L) :
    n * f.1 ≤ ((box (2 * n)).filter fun x => x ∈ occupied (familyField f)).card := by
  classical
  let v : Fin f.1 × Fin n → Vertex := fun q => (f.2 q.1).2.2.getVert q.2
  have hm : ∀ q ∈ (Finset.univ : Finset (Fin f.1 × Fin n)),
      v q ∈ (box (2 * n)).filter fun x => x ∈ occupied (familyField f) := by
    intro q _
    apply Finset.mem_filter.2
    constructor
    · apply box_mono (show n + (q.2 : ℕ) ≤ 2 * n by omega)
      exact getVert_mem_box _ (hf.1 q.1).2.2.1 _
    · exact ⟨_, familyField_getVert q.1 (by rw [(hf.1 q.1).2.1]; omega)⟩
  have hi : Set.InjOn v (Finset.univ : Finset (Fin f.1 × Fin n)) := by
    intro q _ q' _ he
    have hi : q.1 = q'.1 := packing_index_eq hf he
    have he' : (f.2 q.1).2.2.getVert q.2 = (f.2 q.1).2.2.getVert q'.2 := by
      change (f.2 q.1).2.2.getVert q.2 = (f.2 q'.1).2.2.getVert q'.2 at he
      rwa [← hi] at he
    have hj : (q.2 : ℕ) = q'.2 := (hf.1 q.1).1.getVert_injOn
      (by rw [(hf.1 q.1).2.1]; exact q.2.isLt.le.trans hn)
      (by rw [(hf.1 q.1).2.1]; exact q'.2.isLt.le.trans hn) he'
    exact Prod.ext hi (Fin.ext hj)
  have hh := Finset.card_le_card_of_injOn v hm hi
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm f.1 n] using hh

theorem trace_follows {ω : Config} {n L : ℕ} {f : Family} (hf : IsPacking ω n L f)
    {i : Fin f.1} {u v : Vertex} (p : grid.Walk u v) (hp : Follows (familyField f) p)
    {j : ℕ} (hj : j ≤ (f.2 i).2.2.length) (hs : (f.2 i).2.2.getVert j = u) :
    j + p.length ≤ (f.2 i).2.2.length ∧
      ∀ a ≤ p.length, p.getVert a = (f.2 i).2.2.getVert (j + a) := by
  induction p generalizing j with
  | nil =>
    refine ⟨by simpa only [Walk.length_nil, Nat.add_zero] using hj, ?_⟩
    intro a ha
    have : a = 0 := by simpa only [Walk.length_nil, Nat.le_zero] using ha
    simpa only [this, Nat.add_zero, Walk.getVert_zero] using hs.symm
  | @cons u v w h p ih =>
    have hk := hp ⟨⟨u, v⟩, h⟩ (by simp)
    obtain ⟨i', j', hj', hx', hy'⟩ := (familyField_eq_true _ _ _).1 hk
    have hii : i = i' := packing_index_eq hf (hs.trans hx'.symm)
    subst i'
    have hjj : j = j' := (hf.1 i).1.getVert_injOn hj hj'.le (hs.trans hx'.symm)
    subst j'
    have hs' : (f.2 i).2.2.getVert (j + 1) = v := by
      simpa only [Planar.unitVec_dirIndex_sub (Glue.grid_eq_squareLattice ▸ h),
        add_sub_cancel] using hy'
    have hpp : Follows (familyField f) p := fun d hd => hp d (by simp [hd])
    obtain ⟨hbound, htrace⟩ := ih hpp (by omega) hs'
    refine ⟨by simp only [Walk.length_cons]; omega, ?_⟩
    intro a ha
    cases a with
    | zero => simpa only [Walk.getVert_zero, Nat.add_zero] using hs.symm
    | succ a =>
      rw [Walk.getVert_cons_succ]
      simpa only [Nat.add_assoc, Nat.add_comm 1 a] using htrace a (by
        simp only [Walk.length_cons] at ha; omega)

theorem isGeodesic_subwalk {ω : Config} {a b u v : Vertex} {p : grid.Walk u v}
    {q : grid.Walk a b} (hp : IsGeodesic ω p) (hq : q.IsSubwalk p) : IsGeodesic ω q := by
  obtain ⟨r, s, rfl⟩ := hq
  have : Nonempty (grid.Walk a b) := ⟨q⟩
  apply le_antisymm ?_ (Glue.passageTime_le ω q)
  apply le_ciInf
  intro q'
  have hh := Glue.passageTime_le ω ((r.append q').append s)
  rw [← hp, Glue.walkCost_append, Glue.walkCost_append,
    Glue.walkCost_append, Glue.walkCost_append] at hh
  exact (add_le_add_iff_left _).1 ((add_le_add_iff_right _).1 hh)

theorem directedGeodesics_familyField {ω : Config} {n L : ℕ} {f : Family}
    (hf : IsPacking ω n L f) : DirectedGeodesics (ω, familyField f) := by
  intro u v p hp
  cases p with
  | nil => exact (Shape.passageTime_self ω u).symm
  | @cons _ v _ h p =>
    have hk := hp ⟨⟨u, v⟩, h⟩ (by simp)
    obtain ⟨i, j, hj, hx, -⟩ := (familyField_eq_true _ _ _).1 hk
    let r := Walk.cons h p
    obtain ⟨hb, ht⟩ := trace_follows hf r hp hj.le hx
    let q := ((f.2 i).2.2.drop j).take r.length
    have hqgeo : IsGeodesic ω q := isGeodesic_subwalk (hf.1 i).2.2.2
      ((Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _))
    have hqe : ((f.2 i).2.2.drop j).getVert r.length = r.getVert r.length := by
      rw [Walk.drop_getVert]
      exact (ht _ le_rfl).symm
    let q' : grid.Walk u _ := q.copy hx (hqe.trans r.getVert_length)
    have he : r = q' := by
      apply Walk.ext_getVert_le_length
      · simp only [q', q, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      · intro a ha
        simp only [q', q, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert,
          Nat.min_eq_right ha]
        exact ht a ha
    have hq'geo : IsGeodesic ω q' := by
      change walkCost ω (q.copy hx (hqe.trans r.getVert_length)) = passageTime ω u _
      rw [Glue.walkCost_copy, hqgeo]
      exact congrArg₂ (passageTime ω) hx (hqe.trans r.getVert_length)
    change IsGeodesic ω r
    rw [he]
    exact hq'geo

end AhlbergHoffman.A2.PartC.Packing
