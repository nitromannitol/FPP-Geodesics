/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxCutTransport

/-!
# Finite ancestry and forward escape imply coalescence

No transition between consecutive forward coalescence classes can occur on any cut. Last visits
move arbitrary roots to a common cut, where their tails stay forward and hence coalesce.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_contact_lastVisit (e : Bool) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (ht : Tendsto (fun k => contactNormal e (g k)) atTop atTop)
    {M : ℤ} (hM : contactNormal e (g 0) ≤ M) :
    ∃ k, contactNormal e (g k) = M ∧ ∀ j, k < j → M < contactNormal e (g j) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop M))
  let k := Nat.findGreatest (fun i => contactNormal e (g i) ≤ M) N
  have hk : contactNormal e (g k) ≤ M :=
    Nat.findGreatest_spec (P := fun i => contactNormal e (g i) ≤ M) (Nat.zero_le N) hM
  have hafter (j : ℕ) (hkj : k < j) : M < contactNormal e (g j) := by
    by_cases hj : j ≤ N
    · by_contra h
      exact Nat.findGreatest_is_greatest (P := fun i => contactNormal e (g i) ≤ M)
        hkj hj (le_of_not_gt h)
    · exact hN j (by omega)
  have hstep := (abs_le.mp (contactNormal_step_le e (hg k))).2
  have hnext := hafter (k + 1) (Nat.lt_succ_self k)
  exact ⟨k, by omega, hafter⟩

theorem coalesce_of_no_contactCutTransitions (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    (hnot : ∀ i, ¬ contactCutTransition e d 0 i) {a b : ℤ}
    (ha : contactForward e d 0 a) (hb : contactForward e d 0 b) :
    Coalesce (arrowPath d (contactCutPoint e 0 a)) (arrowPath d (contactCutPoint e 0 b)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · by_contra h
    obtain ⟨i, -, -, hi⟩ := exists_contactCutTransition e hab ha hb h
    exact hnot i hi
  · exact ⟨0, 0, fun _ => rfl⟩
  · apply coalesce_symmetric
    by_contra h
    obtain ⟨i, -, -, hi⟩ := exists_contactCutTransition e hba hb ha h
    exact hnot i hi

theorem ae_coalesce_on_contactCut {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {τ : ℤ × ℤ → Ω → Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) Q Q)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) (e : Bool)
    (hNN : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d w x))
    (ht : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (arrowPath (d w) x k)) atTop atTop)
    (hinj : ∀ᵐ w ∂Q, ∀ x, Function.Injective (arrowPath (d w) x))
    (hfinite : ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite) :
    ∀ᵐ w ∂Q, ∀ m a b : ℤ,
      contactForward e (d w) m a → contactForward e (d w) m b →
      Coalesce (arrowPath (d w) (contactCutPoint e m a))
        (arrowPath (d w) (contactCutPoint e m b)) := by
  have h0 : ∀ᵐ w ∂Q, ∀ a b : ℤ,
      contactForward e (d w) 0 a → contactForward e (d w) 0 b →
      Coalesce (arrowPath (d w) (contactCutPoint e 0 a))
        (arrowPath (d w) (contactCutPoint e 0 b)) := by
    filter_upwards [ae_not_contactCutTransition hτ hd hcov e hNN ht hinj hfinite] with w hw a b ha hb
    exact coalesce_of_no_contactCutTransitions e hw ha hb
  have hsh : ∀ᵐ w ∂Q, ∀ m : ℤ, ∀ a b : ℤ,
      contactForward e (d (τ (m, 0) w)) 0 a → contactForward e (d (τ (m, 0) w)) 0 b →
      Coalesce (arrowPath (d (τ (m, 0) w)) (contactCutPoint e 0 a))
        (arrowPath (d (τ (m, 0) w)) (contactCutPoint e 0 b)) :=
    ae_all_iff.mpr fun m => (hτ (m, 0)).quasiMeasurePreserving.ae h0
  filter_upwards [hsh, hcov] with w hw hc m a b ha hb
  have hn : contactNormal e (m, 0) = m := by cases e <;> simp [contactNormal]
  have hFa := contactForward_covariant e (hc (m, 0)) 0 a
  have hFb := contactForward_covariant e (hc (m, 0)) 0 b
  have hCab := coalesce_contactCut_covariant e (hc (m, 0)) 0 a b
  simp only [hn, zero_add, add_zero] at hFa hFb hCab
  exact hCab.mp (hw m a b (hFa.mpr ha) (hFb.mpr hb))

/-- Purely planar stationary-graph theorem, for the axial and diagonal normal. -/
theorem ae_coalesce_of_finite_ancestors_forward {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {τ : ℤ × ℤ → Ω → Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) Q Q)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) (e : Bool)
    (hNN : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d w x))
    (ht : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (arrowPath (d w) x k)) atTop atTop)
    (hinj : ∀ᵐ w ∂Q, ∀ x, Function.Injective (arrowPath (d w) x))
    (hfinite : ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite) :
    ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y) := by
  have hcuts := ae_coalesce_on_contactCut hτ hd hcov e hNN ht hinj hfinite
  filter_upwards [hcuts, hNN, ht] with w hw hN htw x y
  have hadj (x : ℤ × ℤ) (k : ℕ) : Planar.squareLattice.Adj
      (arrowPath (d w) x k) (arrowPath (d w) x (k + 1)) := by
    rw [arrowPath_succ]
    exact hN _
  let M := max (contactNormal e x) (contactNormal e y)
  obtain ⟨i, hi, hitail⟩ := exists_contact_lastVisit e (hadj x) (htw x)
    (M := M) (by simpa only [arrowPath_zero] using le_max_left (contactNormal e x) (contactNormal e y))
  obtain ⟨j, hj, hjtail⟩ := exists_contact_lastVisit e (hadj y) (htw y)
    (M := M) (by simpa only [arrowPath_zero] using le_max_right (contactNormal e x) (contactNormal e y))
  have hxcut : arrowPath (d w) x i = contactCutPoint e M (arrowPath (d w) x i).2 := by
    cases e <;> apply Prod.ext <;> simp only [contactNormal, contactCutPoint,
      Bool.false_eq_true, ite_false, ite_true] at hi ⊢ <;> omega
  have hycut : arrowPath (d w) y j = contactCutPoint e M (arrowPath (d w) y j).2 := by
    cases e <;> apply Prod.ext <;> simp only [contactNormal, contactCutPoint,
      Bool.false_eq_true, ite_false, ite_true] at hj ⊢ <;> omega
  have hxF : contactForward e (d w) M (arrowPath (d w) x i).2 := by
    intro k
    rw [← hxcut, arrowPath_add]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [Nat.add_zero] using hi.ge
    · exact (hitail (i + k) (by omega)).le
  have hyF : contactForward e (d w) M (arrowPath (d w) y j).2 := by
    intro k
    rw [← hycut, arrowPath_add]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [Nat.add_zero] using hj.ge
    · exact (hjtail (j + k) (by omega)).le
  have hc := hw M _ _ hxF hyF
  rw [← hxcut, ← hycut] at hc
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨i + a, j + b, fun k => ?_⟩
  simpa only [arrowPath_add, Nat.add_assoc] using hab k

end AhlbergHoffman.A2.PartA
