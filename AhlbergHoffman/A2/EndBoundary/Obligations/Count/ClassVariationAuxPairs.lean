/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassVariationAuxGeometry
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassVariationAuxOrder

/-!
# Charging one difference per slope class to a finite cyclic list
-/

public section

open Set

namespace AhlbergHoffman.A2.EndBoundary

lemma classVariation_finRotate_neighbors {n : ℕ} (a b : Fin n)
    (h : b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n)) :
    finRotate n a = b ∨ finRotate n b = a := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    rcases h with h | ⟨ha, hb⟩
    · left
      have ha' : a.val < n := by omega
      rw [finRotate_of_lt ha']
      exact Fin.ext h.symm
    · right
      have hb' : b = Fin.last n := Fin.ext (by simp; omega)
      rw [hb', finRotate_last]
      exact Fin.ext ha.symm

/-- For two occurrences of one slope, one is the cyclic successor of the other. -/
lemma classVariation_two_occurrences_rotate {μ : PlaneNorm} {ω : Config}
    (hω : IsMetricConfig ω) {n : ℕ} (g : Fin n → ℕ → ℤ × ℤ)
    (r : Fin n → Plane →L[ℝ] ℝ) (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hr : ∀ i, r i ∈ extremeSlopes μ) (hl : ∀ i, BusemannLinearTo ω (g i) (r i))
    (hccw : ∀ i j k, i < j → j < k → EndsCCW (g i) (g j) (g k))
    (a b : Fin n) (hab : a ≠ b) (heq : r b = r a)
    (hocc : ∀ i, r i = r a → i = a ∨ i = b) :
    finRotate n a = b ∨ finRotate n b = a := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact classVariation_finRotate_neighbors a b
      (classVariation_two_occurrences_adjacent hω g r hg hr hl hccw a b hab heq hocc)
  · exact (classVariation_finRotate_neighbors b a
      (classVariation_two_occurrences_adjacent hω g r hg hr hl hccw b a hba heq.symm
        (fun i hi => (hocc i (hi.trans heq)).symm))).symm

/-- One within-class difference per distinct extreme slope costs at most the full cyclic variation. -/
lemma classVariation_sum_pairs_le {κ : Type*} [Fintype κ] {μ : PlaneNorm} {ω : Config}
    (hω : IsMetricConfig ω) (g : κ × Bool → ℕ → ℤ × ℤ)
    (B : κ × Bool → ℤ × ℤ → ℤ × ℤ → ℝ) (r : κ → Plane →L[ℝ] ℝ)
    (hg : ∀ p, g p ∈ rays ω (g p 0)) (hB : ∀ p, IsBusemann ω (g p) (B p))
    (hr : ∀ c, r c ∈ extremeSlopes μ) (hl : ∀ p, BusemannLinearTo ω (g p) (r p.1))
    (hinj : Function.Injective r) (hnc : ∀ c, ¬ Coalesce (g (c, false)) (g (c, true)))
    (x y : ℤ × ℤ) :
    ∑ c, |B (c, true) x y - B (c, false) x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  classical
  have hdistinct : ∀ p q : κ × Bool, p ≠ q → ¬ Coalesce (g p) (g q) := by
    rintro ⟨c, b⟩ ⟨d, b'⟩ hne hc
    have hcd := hinj (PartA.slope_eq_of_busemannLinearTo_coalesce (hl (c, b)) (hl (d, b')) hc)
    dsimp at hcd
    subst d
    cases b <;> cases b'
    · exact hne rfl
    · exact hnc c hc
    · exact hnc c (Faces.ccwInsert_coalesce_symm hc)
    · exact hne rfl
  let l : List (κ × Bool) := Finset.univ.toList
  have hln : l.Nodup := Finset.nodup_toList _
  have hpw : l.Pairwise fun p q => ¬ Coalesce (g p) (g q) :=
    hln.imp (fun h => hdistinct _ _ h)
  obtain ⟨L, hp, hc⟩ := classVariation_exists_ccw_perm hω g l (fun p _ => hg p) hpw
  have hLn : L.Nodup := hp.nodup_iff.mpr hln
  have hsurj : Function.Surjective L.get := by
    intro p
    have hm : p ∈ L := hp.mem_iff.mpr (by simp [l])
    exact List.mem_iff_get.mp hm
  let e : Fin L.length ≃ κ × Bool := Equiv.ofBijective L.get ⟨hLn.injective_get, hsurj⟩
  have hccw : ∀ i j k : Fin L.length, i < j → j < k →
      EndsCCW (g (e i)) (g (e j)) (g (e k)) := by
    intro i j k hij hjk
    change EndsCCW (g (L.get i)) (g (L.get j)) (g (L.get k))
    simpa using hc.endsCCW (i := i.val) (j := j.val) (k := k.val) hij hjk (by simp)
  have hneighbor (c : κ) :
      finRotate L.length (e.symm (c, false)) = e.symm (c, true) ∨
      finRotate L.length (e.symm (c, true)) = e.symm (c, false) := by
    apply classVariation_two_occurrences_rotate hω (fun i => g (e i))
      (fun i => r (e i).1) (fun i => hg (e i)) (fun i => hr (e i).1)
      (fun i => hl (e i)) hccw
    · intro h
      have := congrArg e h
      simp at this
    · simp
    · intro i hi
      have hi' : (e i).1 = c := hinj (by simpa using hi)
      rcases hbi : (e i).2 with _ | _
      · left
        apply e.injective
        exact Prod.ext (by simpa using hi') (by simpa using hbi)
      · right
        apply e.injective
        exact Prod.ext (by simpa using hi') (by simpa using hbi)
  have hex (c : κ) : ∃ i : Fin L.length, (e i).1 = c ∧
      |B (e (finRotate L.length i)) x y - B (e i) x y| =
        |B (c, true) x y - B (c, false) x y| := by
    rcases hneighbor c with h | h
    · refine ⟨e.symm (c, false), by simp, ?_⟩
      rw [h]
      simp
    · refine ⟨e.symm (c, true), by simp, ?_⟩
      rw [h]
      simp only [Equiv.apply_symm_apply, abs_sub_comm]
  choose edge he hrange using hex
  have hei : Function.Injective edge := by
    intro c d h
    exact (he c).symm.trans ((congrArg (fun i => (e i).1) h).trans (he d))
  let v : Fin L.length → ℝ := fun i => |B (e (finRotate L.length i)) x y - B (e i) x y|
  calc
    ∑ c, |B (c, true) x y - B (c, false) x y| = ∑ c, v (edge c) := by
      exact Finset.sum_congr rfl (fun c _ => (hrange c).symm)
    _ = ∑ i ∈ Finset.univ.image edge, v i := by
      rw [Finset.sum_image]
      exact fun a _ b _ h => hei h
    _ ≤ ∑ i : Fin L.length, v i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)
    _ ≤ 4 * (passageTime ω x y : ℝ) :=
      PartA.sum_abs_busemann_sub_le hω (fun i => hg (e i)) hccw (fun i => hB (e i)) x y

/-- The pair estimate also allows the two representatives of a class to coalesce. -/
lemma classVariation_sum_pairs_le' {κ : Type*} [Fintype κ] {μ : PlaneNorm} {ω : Config}
    (hω : IsMetricConfig ω) (g : κ × Bool → ℕ → ℤ × ℤ)
    (B : κ × Bool → ℤ × ℤ → ℤ × ℤ → ℝ) (r : κ → Plane →L[ℝ] ℝ)
    (hg : ∀ p, g p ∈ rays ω (g p 0)) (hB : ∀ p, IsBusemann ω (g p) (B p))
    (hr : ∀ c, r c ∈ extremeSlopes μ) (hl : ∀ p, BusemannLinearTo ω (g p) (r p.1))
    (hinj : Function.Injective r) (x y : ℤ × ℤ) :
    ∑ c, |B (c, true) x y - B (c, false) x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  classical
  let s : Finset κ := Finset.univ.filter fun c => ¬ Coalesce (g (c, false)) (g (c, true))
  have hz (c : κ) (hc : Coalesce (g (c, false)) (g (c, true))) :
      |B (c, true) x y - B (c, false) x y| = 0 := by
    have he := R418.isBusemann_unique (R418.IsBusemann.of_coalesce (hB (c, false)) hc)
      (hB (c, true))
    rw [he, sub_self, abs_zero]
  calc
    ∑ c, |B (c, true) x y - B (c, false) x y| =
        ∑ c ∈ s, |B (c, true) x y - B (c, false) x y| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : Coalesce (g (c, false)) (g (c, true))
      · simp only [hc, not_true_eq_false, ite_false, hz c hc]
      · simp only [hc, not_false_eq_true, ite_true]
    _ = ∑ c : s, |B (c.val, true) x y - B (c.val, false) x y| := by
      exact (Finset.sum_attach s _).symm
    _ ≤ 4 * (passageTime ω x y : ℝ) :=
      classVariation_sum_pairs_le hω (fun p : s × Bool => g (p.1.val, p.2))
        (fun p => B (p.1.val, p.2)) (fun c => r c.val)
        (fun p => hg (p.1.val, p.2)) (fun p => hB (p.1.val, p.2))
        (fun c => hr c.val) (fun p => hl (p.1.val, p.2))
        (fun c d h => Subtype.ext (hinj h))
        (fun c => (Finset.mem_filter.mp c.property).2) x y

end AhlbergHoffman.A2.EndBoundary
