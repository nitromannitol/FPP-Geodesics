/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.CcwDominatingAux
public import AhlbergHoffman.A2.Faces.Obligations.Area.ListSumMono
public import AhlbergHoffman.A2.Faces.Obligations.Order.CcwInsert

/-!
# Merging finitely many counterclockwise lists

Helpers for `exists_isCCWEndList_dominating` (Part II, Sections 5.1 and 5.2): the list sum is invariant under rotation of the list of potentials, members of a
counterclockwise list can be inserted into another one (members whose end is already present are
skipped), and a counterclockwise list that contains all ends of a second counterclockwise list has a
list sum at least that of the second one.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-! ### Rotation invariance of the list sum -/

theorem ccwDom_zip_rotate_one {α β : Type*} (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) :
    (l₁.rotate 1).zip (l₂.rotate 1) = (l₁.zip l₂).rotate 1 := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b s₂ => simp at h
  | cons a s₁ =>
    cases l₂ with
    | nil => simp at h
    | cons b s₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [List.zip_append h]

theorem ccwDom_listSum_rotate_one (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (W : List (ℤ × ℤ)) :
    listSum ω (fs.rotate 1) W = listSum ω fs W := by
  unfold listSum
  have hz := ccwDom_zip_rotate_one fs (fs.rotate 1) (by simp)
  rw [hz, List.map_rotate]
  exact List.Perm.sum_eq (List.rotate_perm _ 1)

/-- The list sum is invariant under rotation of the list of potentials. -/
theorem ccwDom_listSum_rotate (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (W : List (ℤ × ℤ)) (k : ℕ) :
    listSum ω (fs.rotate k) W = listSum ω fs W := by
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate fs k 1, ccwDom_listSum_rotate_one, ih]

/-! ### Equal ends have equal potentials -/

/-- Coalescing paths have the same Busemann function. -/
theorem ccwDom_isBusemann_eq_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ}
    {B B' : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (hB' : IsBusemann ω h B')
    (hc : Coalesce g h) : B = B' := by
  obtain ⟨a, c, hac⟩ := hc
  funext x y
  have h1 := (hB x y).comp (tendsto_add_atTop_nat a)
  have h2 := (hB' x y).comp (tendsto_add_atTop_nat c)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]

/-! ### Merging -/

/-- Members of a list can be inserted into a counterclockwise list of represented ends, keeping the
original list as a sub-list, so that the result is counterclockwise and contains an index with the
same end as each given member. -/
theorem ccwDom_exists_merge (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (hH : ∀ i, IsRepresentedEnd ω (H i)) :
    ∀ (m l : List ι), IsCCWEndList (l.map fun i => H i 0) →
      ∃ r : List ι, IsCCWEndList (r.map fun i => H i 0) ∧ l.Sublist r ∧
        ∀ x ∈ m, ∃ y ∈ r, Coalesce (H x 0) (H y 0) := by
  have hray : ∀ i, H i 0 ∈ rays ω (H i 0 0) := by
    intro i
    rw [(hH i).apply_zero 0]
    exact (hH i).mem_rays 0
  intro m
  induction m with
  | nil => exact fun l hl => ⟨l, hl, List.Sublist.refl _, by simp⟩
  | cons x m ih =>
    intro l hl
    by_cases hx : ∃ y ∈ l, Coalesce (H x 0) (H y 0)
    · obtain ⟨r, hr, hsub, hmem⟩ := ih l hl
      refine ⟨r, hr, hsub, fun x' hx' => ?_⟩
      rcases List.mem_cons.1 hx' with rfl | hx'
      · obtain ⟨y, hy, hc⟩ := hx
        exact ⟨y, hsub.subset hy, hc⟩
      · exact hmem x' hx'
    · push Not at hx
      have hins := exists_insertIdx_isCCWEndList (l.map fun i => H i 0) (H x 0)
        (fun h hh => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
          exact Glue.isRay_planar hω.1 ((hH i).isRay 0))
        (Glue.isRay_planar hω.1 ((hH x).isRay 0))
        (hl.pairwise.imp_of_mem fun {h h'} hh hh' hnc => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
          obtain ⟨i', -, rfl⟩ := List.mem_map.1 hh'
          exact PartA.finite_range_inter_of_not_coalesce hω (hray i) (hray i') hnc)
        (fun h hh => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
          exact PartA.finite_range_inter_of_not_coalesce hω (hray x) (hray i) (hx i hi))
        hl
        (fun h hh => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
          exact hx i hi)
      obtain ⟨j, hj, -, hjccw⟩ := hins
      rw [List.length_map] at hj
      rw [← List.map_insertIdx] at hjccw
      obtain ⟨r, hr, hsub, hmem⟩ := ih (l.insertIdx j x) hjccw
      refine ⟨r, hr, (List.sublist_insertIdx l j x).trans hsub, fun x' hx' => ?_⟩
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact ⟨x', hsub.subset ((List.mem_insertIdx hj).2 (Or.inl rfl)),
          ccwDom_coalesce_refl _⟩
      · exact hmem x' hx'

/-- A counterclockwise list containing all ends of a second counterclockwise list has a list sum on
every unit face at least that of the second list. -/
theorem ccwDom_listSum_le_of_classes (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    {r m : List ι} (hr : IsCCWEndList (r.map fun i => H i 0))
    (hm : IsCCWEndList (m.map fun i => H i 0))
    (hmr : ∀ x ∈ m, ∃ y ∈ r, Coalesce (H x 0) (H y 0)) (z : ℤ × ℤ) :
    listSum ω (m.map fun i => B i 0) (unitFace z) ≤ listSum ω (r.map fun i => B i 0) (unitFace z) := by
  classical
  set r₀ : List ι := r.filter fun y => decide (∃ x ∈ m, Coalesce (H y 0) (H x 0)) with hdef
  have hsub : r₀.Sublist r := List.filter_sublist
  have hr₀ : IsCCWEndList (r₀.map fun i => H i 0) :=
    ccwDom_isCCWEndList_sublist (fun i => H i 0) hsub hr
  have h1 : ∀ x ∈ m, ∃ y ∈ r₀, Coalesce (H x 0) (H y 0) := by
    intro x hx
    obtain ⟨y, hy, hc⟩ := hmr x hx
    refine ⟨y, ?_, hc⟩
    rw [hdef, List.mem_filter]
    exact ⟨hy, by simpa using ⟨x, hx, ccwDom_coalesce_symm hc⟩⟩
  have h2 : ∀ y ∈ r₀, ∃ x ∈ m, Coalesce (H y 0) (H x 0) := by
    intro y hy
    rw [hdef, List.mem_filter] at hy
    simpa using hy.2
  obtain ⟨k, hk⟩ := ccwDom_exists_rotate_forall₂ (fun i => H i 0) hm hr₀ h1 h2
  have hmap : ∀ {p q : List ι}, List.Forall₂ (fun x y => Coalesce (H x 0) (H y 0)) p q →
      p.map (fun i => B i 0) = q.map (fun i => B i 0) := by
    intro p q hpq
    induction hpq with
    | nil => rfl
    | cons hab _ ih =>
      simp only [List.map_cons, ih]
      rw [congrFun (ccwDom_isBusemann_eq_of_coalesce (hB _) (hB _) hab) 0]
  have heq := hmap hk
  rw [heq, List.map_rotate, ccwDom_listSum_rotate]
  exact (listSum_nonneg_and_le_of_sublist ω hω H B hH hB r r₀ hr hsub z).2

/-- **Counterclockwise lists dominated by one list.** For finitely many counterclockwise lists there is
one counterclockwise list whose list sum is nonnegative and at least that of each given list, on every
unit face. -/
theorem ccwDom_exists_dominating (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (Ls : Set (List ι)) (hfin : Ls.Finite)
    (hLs : ∀ l ∈ Ls, IsCCWEndList (l.map fun i => H i 0)) :
    ∃ l : List ι, IsCCWEndList (l.map fun i => H i 0) ∧
      (∀ z : ℤ × ℤ, 0 ≤ listSum ω (l.map fun i => B i 0) (unitFace z)) ∧
      ∀ l' ∈ Ls, ∀ z : ℤ × ℤ,
        listSum ω (l'.map fun i => B i 0) (unitFace z) ≤
          listSum ω (l.map fun i => B i 0) (unitFace z) := by
  refine Set.Finite.induction_on (motive := fun S _ =>
    (∀ l ∈ S, IsCCWEndList (l.map fun i => H i 0)) →
      ∃ l : List ι, IsCCWEndList (l.map fun i => H i 0) ∧
        (∀ z : ℤ × ℤ, 0 ≤ listSum ω (l.map fun i => B i 0) (unitFace z)) ∧
        ∀ l' ∈ S, ∀ z : ℤ × ℤ,
          listSum ω (l'.map fun i => B i 0) (unitFace z) ≤
            listSum ω (l.map fun i => B i 0) (unitFace z)) Ls hfin ?_ ?_ hLs
  · intro _
    exact ⟨[], IsCCWEndList.nil, by simp, by simp⟩
  · intro m S _ _ ih hccw
    obtain ⟨l, hl, -, hdom⟩ := ih fun l' hl' => hccw l' (Set.mem_insert_of_mem _ hl')
    have hm := hccw m (Set.mem_insert _ _)
    obtain ⟨r, hr, hsub, hmem⟩ := ccwDom_exists_merge ω hω H hH m l hl
    refine ⟨r, hr, fun z => ?_, fun l' hl' z => ?_⟩
    · exact (listSum_nonneg_and_le_of_sublist ω hω H B hH hB r r hr (List.Sublist.refl r) z).1
    · rcases Set.mem_insert_iff.1 hl' with rfl | hl'
      · exact ccwDom_listSum_le_of_classes ω hω H B hH hB hr hm hmem z
      · exact (hdom l' hl' z).trans
          (listSum_nonneg_and_le_of_sublist ω hω H B hH hB r l hr hsub z).2

end AhlbergHoffman.A2.Faces
