/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxCut

/-!
# Measurable cut transitions, arrivals, and long ancestral paths
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem contactForward_covariant (e : Bool) {d d' : ℤ × ℤ → ℤ × ℤ} {z : ℤ × ℤ}
    (hc : ∀ x, d' x = d (x + z)) (m i : ℤ) :
    contactForward e d' m i ↔ contactForward e d (m + contactNormal e z) (i + z.2) := by
  have hp (k : ℕ) := arrowPath_covariant hc (contactCutPoint e m i) k
  simp only [contactCutPoint_add] at hp
  simp only [contactForward, hp, contactNormal_sub, le_sub_iff_add_le]

theorem coalesce_contactCut_covariant (e : Bool) {d d' : ℤ × ℤ → ℤ × ℤ} {z : ℤ × ℤ}
    (hc : ∀ x, d' x = d (x + z)) (m i j : ℤ) :
    Coalesce (arrowPath d' (contactCutPoint e m i)) (arrowPath d' (contactCutPoint e m j)) ↔
      Coalesce (arrowPath d (contactCutPoint e (m + contactNormal e z) (i + z.2)))
        (arrowPath d (contactCutPoint e (m + contactNormal e z) (j + z.2))) := by
  simp only [Coalesce, arrowPath_covariant hc, contactCutPoint_add, sub_left_inj]

theorem contactCutTransition_covariant (e : Bool) {d d' : ℤ × ℤ → ℤ × ℤ} {z : ℤ × ℤ}
    (hc : ∀ x, d' x = d (x + z)) (m i : ℤ) :
    contactCutTransition e d' m i ↔
      contactCutTransition e d (m + contactNormal e z) (i + z.2) := by
  constructor
  · rintro ⟨hi, j, hij, hj, hgap, hnot⟩
    refine ⟨(contactForward_covariant e hc m i).mp hi, j + z.2, by omega,
      (contactForward_covariant e hc m j).mp hj, ?_, ?_⟩
    · intro k hik hkj hk
      apply hgap (k - z.2) (by omega) (by omega)
      apply (contactForward_covariant e hc m (k - z.2)).mpr
      simpa only [sub_add_cancel] using hk
    · exact fun h => hnot ((coalesce_contactCut_covariant e hc m i j).mpr h)
  · rintro ⟨hi, j, hij, hj, hgap, hnot⟩
    refine ⟨(contactForward_covariant e hc m i).mpr hi, j - z.2, by omega, ?_, ?_, ?_⟩
    · apply (contactForward_covariant e hc m (j - z.2)).mpr
      simpa only [sub_add_cancel] using hj
    · intro k hik hkj hk
      exact hgap (k + z.2) (by omega) (by omega) ((contactForward_covariant e hc m k).mp hk)
    · intro h
      apply hnot
      simpa only [sub_add_cancel] using (coalesce_contactCut_covariant e hc m i (j - z.2)).mp h

theorem measurableSet_contactForward {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (e : Bool) (m i : ℤ) : MeasurableSet {w | contactForward e (d w) m i} := by
  simp only [contactForward, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le measurable_const
    ((Measurable.of_discrete (f := contactNormal e)).comp
      (measurable_arrowPath hd (contactCutPoint e m i) k))

theorem measurableSet_coalesce_arrowPaths {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x) (x y : ℤ × ℤ) :
    MeasurableSet {w | Coalesce (arrowPath (d w) x) (arrowPath (d w) y)} := by
  simp only [Coalesce, Set.ofPred_exists, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k =>
    measurableSet_eq_fun (measurable_arrowPath hd x (i + k)) (measurable_arrowPath hd y (j + k))

theorem measurableSet_contactCutTransition {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (e : Bool) (m i : ℤ) : MeasurableSet {w | contactCutTransition e (d w) m i} := by
  have hF (j : ℤ) : Measurable fun w => contactForward e (d w) m j :=
    measurableSet_setOfPred.mp (measurableSet_contactForward hd e m j)
  have hC (j : ℤ) : Measurable fun w => Coalesce
      (arrowPath (d w) (contactCutPoint e m i)) (arrowPath (d w) (contactCutPoint e m j)) :=
    measurableSet_setOfPred.mp (measurableSet_coalesce_arrowPaths hd _ _)
  apply measurableSet_setOfPred.mpr
  exact (hF i).and (Measurable.exists fun j => measurable_const.and ((hF j).and
    ((Measurable.forall fun k => measurable_const.imp (measurable_const.imp (hF k).not)).and
      (hC j).not)))

/-- The first arrival on cut m of the ray selected at i on cut zero has cut coordinate j. -/
def contactArrival (e : Bool) (d : ℤ × ℤ → ℤ × ℤ) (m i j : ℤ) : Prop :=
  contactCutTransition e d 0 i ∧ ∃ k : ℕ,
    contactNormal e (arrowPath d (contactCutPoint e 0 i) k) = m ∧
    (∀ l < k, contactNormal e (arrowPath d (contactCutPoint e 0 i) l) < m) ∧
    (arrowPath d (contactCutPoint e 0 i) k).2 = j

theorem measurableSet_contactArrival {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (e : Bool) (m i j : ℤ) : MeasurableSet {w | contactArrival e (d w) m i j} := by
  have hN (k : ℕ) : Measurable fun w =>
      contactNormal e (arrowPath (d w) (contactCutPoint e 0 i) k) :=
    (Measurable.of_discrete (f := contactNormal e)).comp
      (measurable_arrowPath hd (contactCutPoint e 0 i) k)
  have hT (k : ℕ) : Measurable fun w => (arrowPath (d w) (contactCutPoint e 0 i) k).2 :=
    measurable_snd.comp (measurable_arrowPath hd _ k)
  apply measurableSet_setOfPred.mpr
  exact (measurableSet_setOfPred.mp (measurableSet_contactCutTransition hd e 0 i)).and
    (Measurable.exists fun k => (measurableSet_setOfPred.mp
      (measurableSet_eq_fun (hN k) measurable_const)).and
      ((Measurable.forall fun l => measurable_const.imp
        (measurableSet_setOfPred.mp (measurableSet_lt (hN l) measurable_const))).and
        (measurableSet_setOfPred.mp (measurableSet_eq_fun (hT k) measurable_const))))

theorem contactArrival_covariant (e : Bool) {d d' : ℤ × ℤ → ℤ × ℤ} (t : ℤ)
    (hc : ∀ x, d' x = d (x + contactCutPoint e 0 t)) (m i j : ℤ) :
    contactArrival e d' m i j ↔ contactArrival e d m (i + t) (j + t) := by
  have htr := contactCutTransition_covariant e hc 0 i
  simp only [contactNormal_cutPoint, zero_add, contactCutPoint_snd] at htr
  have hp (k : ℕ) := arrowPath_covariant hc (contactCutPoint e 0 i) k
  simp only [contactCutPoint_add, contactNormal_cutPoint, contactCutPoint_snd,
    zero_add] at hp
  simp only [contactArrival, htr, hp, contactNormal_sub, contactNormal_cutPoint,
    sub_zero, Prod.snd_sub, contactCutPoint_snd, sub_eq_iff_eq_add]

theorem contactArrival_unique_target {e : Bool} {d : ℤ × ℤ → ℤ × ℤ} {m i j l : ℤ}
    (hj : contactArrival e d m i j) (hl : contactArrival e d m i l) : j = l := by
  obtain ⟨-, k, hk, hkfirst, hkT⟩ := hj
  obtain ⟨-, n, hn, hnfirst, hnT⟩ := hl
  have hkn : k = n := by
    rcases lt_trichotomy k n with h | h | h
    · have := hnfirst k h
      omega
    · exact h
    · have := hkfirst n h
      omega
  rw [← hkT, ← hnT, hkn]

theorem contactArrival_vertex {e : Bool} {d : ℤ × ℤ → ℤ × ℤ} {m i j : ℤ}
    (h : contactArrival e d m i j) :
    ∃ k, arrowPath d (contactCutPoint e 0 i) k = contactCutPoint e m j := by
  obtain ⟨-, k, hk, -, ht⟩ := h
  refine ⟨k, ?_⟩
  cases e <;> apply Prod.ext <;> simp only [contactCutPoint, contactNormal,
    ite_true, Bool.false_eq_true, ite_false] at hk ht ⊢ <;> omega

/-- An ancestor at least n arrows back. -/
def contactDeep (d : ℤ × ℤ → ℤ × ℤ) (n : ℕ) (y : ℤ × ℤ) : Prop :=
  ∃ x : ℤ × ℤ, ∃ k : ℕ, n ≤ k ∧ arrowPath d x k = y

theorem measurableSet_contactDeep {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (n : ℕ) (y : ℤ × ℤ) : MeasurableSet {w | contactDeep (d w) n y} := by
  apply measurableSet_setOfPred.mpr
  exact Measurable.exists fun x => Measurable.exists fun k => measurable_const.and
    (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_arrowPath hd x k)
      measurable_const))

theorem contactDeep_covariant {d d' : ℤ × ℤ → ℤ × ℤ} {z : ℤ × ℤ}
    (hc : ∀ x, d' x = d (x + z)) (n : ℕ) (y : ℤ × ℤ) :
    contactDeep d' n y ↔ contactDeep d n (y + z) := by
  constructor
  · rintro ⟨x, k, hn, hk⟩
    refine ⟨x + z, k, hn, ?_⟩
    simpa only [arrowPath_covariant hc, sub_eq_iff_eq_add] using hk
  · rintro ⟨x, k, hn, hk⟩
    refine ⟨x - z, k, hn, ?_⟩
    rw [arrowPath_covariant hc, sub_add_cancel, hk, add_sub_cancel_right]

theorem eventually_not_contactDeep_of_finite {d : ℤ × ℤ → ℤ × ℤ}
    (hinj : ∀ x, Function.Injective (arrowPath d x)) {y : ℤ × ℤ}
    (hfin : (ancestors (arrowPath d) y).Finite) :
    ∀ᶠ n in atTop, ¬ contactDeep d n y := by
  classical
  let : Fintype (ancestors (arrowPath d) y) := hfin.fintype
  let f : (ancestors (arrowPath d) y) → ℕ := fun x => Classical.choose x.property
  have hf (x : ancestors (arrowPath d) y) : arrowPath d x (f x) = y :=
    Classical.choose_spec x.property
  obtain ⟨K, hK⟩ := (Set.finite_range f).bddAbove
  filter_upwards [eventually_gt_atTop K] with n hn
  rintro ⟨x, k, hnk, hk⟩
  let u : ancestors (arrowPath d) y := ⟨x, k, hk⟩
  have hku : k = f u := hinj x (hk.trans (hf u).symm)
  have hfu := hK (Set.mem_range_self u)
  omega

end AhlbergHoffman.A2.PartA
