/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# First return maps: deterministic and measurability facts

Elementary properties of `firstReturnTime`, `firstReturnMap`, `biRecurrentSet` and `returnTimeSum`
(for the induced Atkinson recurrence and the proof that the corner end intervals are empty):

* the minimality of the first return time, and the measurability of `firstReturnTime` and
  `firstReturnMap`;
* the two-sided recurrent part is measurable, invariant under the first return map, and the first
  return map of `T.symm` inverts that of `T` on it;
* `inducedEquiv T hU`: the induced measurable equivalence (the first return map on the recurrent
  part, the identity elsewhere), its iterates `T^[n_k]` and the induced Birkhoff sums.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartE

variable {α : Type*}

/-! ### The first return time -/

open Classical in
private theorem firstReturnTime_eq_find {T : α → α} {U : Set α} {x : α}
    (h : ∃ n, 0 < n ∧ T^[n] x ∈ U) : firstReturnTime T U x = Nat.find h := by
  unfold firstReturnTime
  exact dite_eq_left h

private theorem firstReturnTime_eq_zero {T : α → α} {U : Set α} {x : α}
    (h : ¬ ∃ n, 0 < n ∧ T^[n] x ∈ U) : firstReturnTime T U x = 0 := by
  unfold firstReturnTime
  exact dite_eq_right h

private theorem firstReturnTime_spec {T : α → α} {U : Set α} {x : α}
    (h : ∃ n, 0 < n ∧ T^[n] x ∈ U) :
    0 < firstReturnTime T U x ∧ T^[firstReturnTime T U x] x ∈ U := by
  classical
  rw [firstReturnTime_eq_find h]
  exact Nat.find_spec h

theorem firstReturnTime_pos_iff {T : α → α} {U : Set α} {x : α} :
    0 < firstReturnTime T U x ↔ ∃ n, 0 < n ∧ T^[n] x ∈ U := by
  constructor
  · intro hpos
    by_contra hne
    rw [firstReturnTime_eq_zero hne] at hpos
    exact lt_irrefl 0 hpos
  · intro h
    exact (firstReturnTime_spec h).1

theorem firstReturnMap_mem {T : α → α} {U : Set α} {x : α} (h : ∃ n, 0 < n ∧ T^[n] x ∈ U) :
    firstReturnMap T U x ∈ U :=
  (firstReturnTime_spec h).2

theorem iterate_notMem_of_lt_firstReturnTime {T : α → α} {U : Set α} {x : α} {k : ℕ}
    (hk0 : 0 < k) (hk : k < firstReturnTime T U x) : T^[k] x ∉ U := by
  classical
  have h : ∃ n, 0 < n ∧ T^[n] x ∈ U := firstReturnTime_pos_iff.1 (lt_trans hk0 hk)
  rw [firstReturnTime_eq_find h] at hk
  exact fun hmem => Nat.find_min h hk ⟨hk0, hmem⟩

theorem firstReturnTime_le {T : α → α} {U : Set α} {x : α} {n : ℕ} (hn : 0 < n)
    (hnU : T^[n] x ∈ U) : firstReturnTime T U x ≤ n := by
  classical
  have h : ∃ n, 0 < n ∧ T^[n] x ∈ U := ⟨n, hn, hnU⟩
  rw [firstReturnTime_eq_find h]
  exact Nat.find_min' h ⟨hn, hnU⟩

private theorem firstReturnTime_eq_iff {T : α → α} {U : Set α} {x : α} {n : ℕ} :
    firstReturnTime T U x = n ↔
      (0 < n ∧ T^[n] x ∈ U ∧ ∀ k, 0 < k → k < n → T^[k] x ∉ U) ∨
        (n = 0 ∧ ∀ k, 0 < k → T^[k] x ∉ U) := by
  by_cases h : ∃ n, 0 < n ∧ T^[n] x ∈ U
  · obtain ⟨hpos, hmem⟩ := firstReturnTime_spec h
    constructor
    · rintro rfl
      exact Or.inl ⟨hpos, hmem, fun k hk0 hk => iterate_notMem_of_lt_firstReturnTime hk0 hk⟩
    · rintro (⟨hn, hnU, hmin⟩ | ⟨rfl, hall⟩)
      · refine le_antisymm (firstReturnTime_le hn hnU) ?_
        by_contra hlt
        exact hmin _ hpos (not_le.1 hlt) hmem
      · obtain ⟨m, hm, hmU⟩ := h
        exact absurd hmU (hall m hm)
  · rw [firstReturnTime_eq_zero h]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, fun k hk hkU => h ⟨k, hk, hkU⟩⟩
    · rintro (⟨hn, hnU, -⟩ | ⟨rfl, -⟩)
      · exact absurd ⟨n, hn, hnU⟩ h
      · rfl

variable [MeasurableSpace α]

theorem measurable_firstReturnTime {T : α → α} (hT : Measurable T) {U : Set α}
    (hU : MeasurableSet U) : Measurable (firstReturnTime T U) := by
  have hE : ∀ k, MeasurableSet (T^[k] ⁻¹' U) := fun k => (hT.iterate k) hU
  refine measurable_to_countable' fun n => ?_
  have hset : firstReturnTime T U ⁻¹' {n} =
      (if 0 < n then T^[n] ⁻¹' U ∩ ⋂ k, ⋂ (_ : 0 < k ∧ k < n), (T^[k] ⁻¹' U)ᶜ
        else ⋂ k, ⋂ (_ : 0 < k), (T^[k] ⁻¹' U)ᶜ) := by
    ext x
    by_cases hn : 0 < n
    · rw [ite_eq_left hn]
      simp only [mem_preimage, mem_singleton_iff, firstReturnTime_eq_iff, mem_inter_iff, mem_iInter,
        mem_compl_iff, and_imp]
      constructor
      · rintro (⟨-, h1, h2⟩ | ⟨h0, -⟩)
        · exact ⟨h1, fun k hk0 hk => h2 k hk0 hk⟩
        · omega
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨hn, h1, fun k hk0 hk => h2 k hk0 hk⟩
    · rw [ite_eq_right hn]
      have h0 : n = 0 := by omega
      subst h0
      simp only [mem_preimage, mem_singleton_iff, firstReturnTime_eq_iff, mem_iInter, mem_compl_iff,
        lt_irrefl, false_and, true_and, false_or]
  rw [hset]
  split_ifs
  · exact (hE n).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hE k).compl)
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hE k).compl

theorem measurable_firstReturnMap {T : α → α} (hT : Measurable T) {U : Set α}
    (hU : MeasurableSet U) : Measurable (firstReturnMap T U) := by
  have h1 : Measurable fun p : α × ℕ => T^[p.2] p.1 :=
    measurable_from_prod_countable_left fun n => hT.iterate n
  exact h1.comp (measurable_id.prodMk (measurable_firstReturnTime hT hU))

/-! ### The recurrent part -/

theorem biRecurrentSet_subset (T : α ≃ᵐ α) (U : Set α) : biRecurrentSet T U ⊆ U :=
  fun _ hx => hx.1

private theorem measurableSet_setOf_frequently {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n)) :
    MeasurableSet {x | ∃ᶠ n in atTop, x ∈ S n} := by
  have : {x | ∃ᶠ n in atTop, x ∈ S n} = ⋂ N, ⋃ n, ⋃ (_ : N ≤ n), S n := by
    ext x
    simp [Filter.frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hS n

theorem measurableSet_biRecurrentSet (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) :
    MeasurableSet (biRecurrentSet T U) := by
  have h1 : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ T^[n] ⁻¹' U} :=
    measurableSet_setOf_frequently fun n => (T.measurable.iterate n) hU
  have h2 : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ T.symm^[n] ⁻¹' U} :=
    measurableSet_setOf_frequently fun n => (T.symm.measurable.iterate n) hU
  exact hU.inter (h1.inter h2)

theorem biRecurrentSet_symm (T : α ≃ᵐ α) (U : Set α) :
    biRecurrentSet T.symm U = biRecurrentSet T U := by
  ext x
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

theorem firstReturnTime_pos_of_mem_biRecurrentSet {T : α ≃ᵐ α} {U : Set α} {x : α}
    (hx : x ∈ biRecurrentSet T U) : 0 < firstReturnTime T U x := by
  obtain ⟨n, hnU, hn⟩ := (hx.2.1.and_eventually (eventually_gt_atTop 0)).exists
  exact firstReturnTime_pos_iff.2 ⟨n, hn, hnU⟩

/-- Inverse iterates cancel: `T.symm^[k] (T^[n] x) = T^[n - k] x` for `k ≤ n`. -/
theorem firstReturn_symm_iterate_iterate_apply (T : α ≃ᵐ α) {k n : ℕ} (hkn : k ≤ n) (x : α) :
    T.symm^[k] (T^[n] x) = T^[n - k] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left, Function.iterate_add_apply]
  exact (Function.LeftInverse.iterate (fun y => T.symm_apply_apply y) k) _

theorem firstReturn_symm_iterate_iterate_self (T : α ≃ᵐ α) (n : ℕ) (x : α) :
    T.symm^[n] (T^[n] x) = x :=
  (Function.LeftInverse.iterate (fun y => T.symm_apply_apply y) n) x

theorem firstReturn_iterate_symm_iterate_self (T : α ≃ᵐ α) (n : ℕ) (x : α) :
    T^[n] (T.symm^[n] x) = x :=
  (Function.LeftInverse.iterate (fun y => T.apply_symm_apply y) n) x

private theorem frequently_atTop_add {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (k : ℕ) :
    ∃ᶠ n in atTop, P (n + k) := by
  rw [Filter.frequently_atTop] at h ⊢
  intro a
  obtain ⟨b, hb, hP⟩ := h (a + k)
  exact ⟨b - k, by omega, by simpa [Nat.sub_add_cancel (by omega : k ≤ b)] using hP⟩

private theorem frequently_atTop_sub {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (k : ℕ) :
    ∃ᶠ n in atTop, k ≤ n ∧ P (n - k) := by
  rw [Filter.frequently_atTop] at h ⊢
  intro a
  obtain ⟨b, hb, hP⟩ := h a
  exact ⟨b + k, by omega, by omega, by simpa using hP⟩

theorem firstReturnMap_mem_biRecurrentSet {T : α ≃ᵐ α} {U : Set α} {x : α}
    (hx : x ∈ biRecurrentSet T U) : firstReturnMap T U x ∈ biRecurrentSet T U := by
  have hpos := firstReturnTime_pos_of_mem_biRecurrentSet hx
  have hex : ∃ n, 0 < n ∧ T^[n] x ∈ U := firstReturnTime_pos_iff.1 hpos
  refine ⟨firstReturnMap_mem hex, ?_, ?_⟩
  · refine (frequently_atTop_add hx.2.1 (firstReturnTime T U x)).mono fun n hn => ?_
    rw [firstReturnMap, ← Function.iterate_add_apply]
    exact hn
  · refine (frequently_atTop_sub hx.2.2 (firstReturnTime T U x)).mono fun n hn => ?_
    obtain ⟨hkn, hP⟩ := hn
    have : T.symm^[n] (firstReturnMap T U x) = T.symm^[n - firstReturnTime T U x] x := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
      rw [hm, Nat.add_sub_cancel_left, firstReturnMap, add_comm, Function.iterate_add_apply,
        firstReturn_symm_iterate_iterate_self]
    rw [this]
    exact hP

theorem firstReturnMap_symm_firstReturnMap {T : α ≃ᵐ α} {U : Set α} {x : α}
    (hx : x ∈ biRecurrentSet T U) : firstReturnMap T.symm U (firstReturnMap T U x) = x := by
  have hpos : 0 < firstReturnTime T U x := firstReturnTime_pos_of_mem_biRecurrentSet hx
  have hy : T.symm^[firstReturnTime T U x] (firstReturnMap T U x) = x :=
    firstReturn_symm_iterate_iterate_self T _ x
  have hex : ∃ n, 0 < n ∧ T.symm^[n] (firstReturnMap T U x) ∈ U :=
    ⟨firstReturnTime T U x, hpos, by rw [hy]; exact hx.1⟩
  have hs : firstReturnTime T.symm U (firstReturnMap T U x) = firstReturnTime T U x := by
    refine le_antisymm (firstReturnTime_le hpos (by rw [hy]; exact hx.1)) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨hs0, hsU⟩ := firstReturnTime_spec hex
    have hxs : T.symm^[firstReturnTime T.symm U (firstReturnMap T U x)] (firstReturnMap T U x) =
        T^[firstReturnTime T U x - firstReturnTime T.symm U (firstReturnMap T U x)] x :=
      firstReturn_symm_iterate_iterate_apply T hlt.le x
    rw [hxs] at hsU
    exact iterate_notMem_of_lt_firstReturnTime (by omega) (by omega) hsU
  show T.symm^[firstReturnTime T.symm U (firstReturnMap T U x)] (firstReturnMap T U x) = x
  rw [hs]
  exact hy

/-! ### The induced equivalence -/

open Classical in
/-- The induced map of `T` on `U`: the first return map on `biRecurrentSet T U`, the identity elsewhere. -/
noncomputable def inducedEquiv (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) : α ≃ᵐ α where
  toFun := (biRecurrentSet T U).piecewise (firstReturnMap T U) id
  invFun := (biRecurrentSet T U).piecewise (firstReturnMap T.symm U) id
  left_inv x := by
    by_cases hx : x ∈ biRecurrentSet T U
    · rw [Set.piecewise_eq_of_mem _ _ _ hx,
        Set.piecewise_eq_of_mem _ _ _ (firstReturnMap_mem_biRecurrentSet hx)]
      exact firstReturnMap_symm_firstReturnMap hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, id, Set.piecewise_eq_of_notMem _ _ _ hx, id]
  right_inv x := by
    by_cases hx : x ∈ biRecurrentSet T U
    · have hx' : x ∈ biRecurrentSet T.symm U := by rw [biRecurrentSet_symm]; exact hx
      have hy : firstReturnMap T.symm U x ∈ biRecurrentSet T U := by
        rw [← biRecurrentSet_symm]
        exact firstReturnMap_mem_biRecurrentSet hx'
      rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy]
      exact firstReturnMap_symm_firstReturnMap hx'
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, id, Set.piecewise_eq_of_notMem _ _ _ hx, id]
  measurable_toFun :=
    Measurable.piecewise (measurableSet_biRecurrentSet T hU)
      (measurable_firstReturnMap T.measurable hU) measurable_id
  measurable_invFun :=
    Measurable.piecewise (measurableSet_biRecurrentSet T hU)
      (measurable_firstReturnMap T.symm.measurable hU) measurable_id

theorem inducedEquiv_apply_of_mem (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) {x : α}
    (hx : x ∈ biRecurrentSet T U) : inducedEquiv T hU x = firstReturnMap T U x := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem inducedEquiv_symm_apply_of_mem (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) {x : α}
    (hx : x ∈ biRecurrentSet T U) : (inducedEquiv T hU).symm x = firstReturnMap T.symm U x := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem mapsTo_inducedEquiv (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) :
    MapsTo (inducedEquiv T hU) (biRecurrentSet T U) (biRecurrentSet T U) := fun x hx => by
  rw [inducedEquiv_apply_of_mem T hU hx]
  exact firstReturnMap_mem_biRecurrentSet hx

/-! ### Return times and induced Birkhoff sums -/

omit [MeasurableSpace α] in
private theorem returnTimeSum_zero_apply (T : α → α) (U : Set α) (x : α) :
    returnTimeSum T U 0 x = 0 :=
  birkhoffSum_zero_apply _ _ _

omit [MeasurableSpace α] in
private theorem returnTimeSum_succ (T : α → α) (U : Set α) (k : ℕ) (x : α) :
    returnTimeSum T U (k + 1) x =
      returnTimeSum T U k x + firstReturnTime T U ((firstReturnMap T U)^[k] x) :=
  birkhoffSum_succ_apply _ _ _ _

private theorem iterate_firstReturnMap_mem {T : α ≃ᵐ α} {U : Set α} {x : α}
    (hx : x ∈ biRecurrentSet T U) (k : ℕ) : (firstReturnMap T U)^[k] x ∈ biRecurrentSet T U :=
  (MapsTo.iterate (fun _ hy => firstReturnMap_mem_biRecurrentSet hy) k) hx

omit [MeasurableSpace α] in
private theorem iterate_firstReturnMap_eq_iterate (T : α → α) (U : Set α) (x : α) (k : ℕ) :
    (firstReturnMap T U)^[k] x = T^[returnTimeSum T U k x] x := by
  induction k with
  | zero => simp [returnTimeSum_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', returnTimeSum_succ, ih, firstReturnMap, add_comm,
      Function.iterate_add_apply]

private theorem iterate_inducedEquiv_eq_iterate_firstReturnMap (T : α ≃ᵐ α) {U : Set α}
    (hU : MeasurableSet U) {x : α} (hx : x ∈ biRecurrentSet T U) (k : ℕ) :
    (inducedEquiv T hU)^[k] x = (firstReturnMap T U)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hz : (firstReturnMap T U)^[k] x ∈ biRecurrentSet T U := iterate_firstReturnMap_mem hx k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      inducedEquiv_apply_of_mem T hU hz]

theorem iterate_inducedEquiv (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) {x : α}
    (hx : x ∈ biRecurrentSet T U) (k : ℕ) :
    (inducedEquiv T hU)^[k] x = T^[returnTimeSum T U k x] x := by
  rw [iterate_inducedEquiv_eq_iterate_firstReturnMap T hU hx k, iterate_firstReturnMap_eq_iterate T U x k]

theorem returnTimeSum_eq_birkhoffSum_inducedEquiv (T : α ≃ᵐ α) {U : Set α}
    (hU : MeasurableSet U) {x : α} (hx : x ∈ biRecurrentSet T U) (k : ℕ) :
    returnTimeSum T U k x = birkhoffSum (inducedEquiv T hU) (firstReturnTime T U) k x := by
  simp only [returnTimeSum, birkhoffSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [iterate_inducedEquiv_eq_iterate_firstReturnMap T hU hx i]

theorem strictMono_returnTimeSum {T : α ≃ᵐ α} {U : Set α} {x : α}
    (hx : x ∈ biRecurrentSet T U) : StrictMono fun k => returnTimeSum T U k x := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hpos := firstReturnTime_pos_of_mem_biRecurrentSet (iterate_firstReturnMap_mem hx k)
  show returnTimeSum T U k x < returnTimeSum T U (k + 1) x
  rw [returnTimeSum_succ]
  omega

theorem le_returnTimeSum {T : α ≃ᵐ α} {U : Set α} {x : α} (hx : x ∈ biRecurrentSet T U)
    (k : ℕ) : k ≤ returnTimeSum T U k x :=
  (strictMono_returnTimeSum hx).id_le k

theorem birkhoffSum_inducedEquiv (T : α ≃ᵐ α) {U : Set α} (hU : MeasurableSet U) {x : α}
    (hx : x ∈ biRecurrentSet T U) (f : α → ℝ) (k : ℕ) :
    birkhoffSum (inducedEquiv T hU) (fun y => birkhoffSum T f (firstReturnTime T U y) y) k x =
      birkhoffSum T f (returnTimeSum T U k x) x := by
  induction k with
  | zero => simp [returnTimeSum_zero_apply, birkhoffSum_zero_apply]
  | succ k ih =>
    rw [birkhoffSum_succ_apply, ih, returnTimeSum_succ, birkhoffSum_add_right_apply,
      iterate_inducedEquiv T hU hx k, iterate_firstReturnMap_eq_iterate T U x k]

end AhlbergHoffman.A2.PartE
