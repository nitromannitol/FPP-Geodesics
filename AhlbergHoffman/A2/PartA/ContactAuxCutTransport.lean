/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxCutMeasure

/-!
# Mass transport from cut transitions to long ancestral paths

Each transition sends one unit to its ray's first hit on cut n. Different transitions have disjoint
rays, so at most one unit reaches a vertex. Stationarity bounds transition intensity by the
probability of ancestry at least n steps long. Finite ancestry makes that probability tend to zero.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_contactArrival (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    (hNN : ∀ x, Planar.squareLattice.Adj x (x + d x))
    (ht : ∀ x, Tendsto (fun k => contactNormal e (arrowPath d x k)) atTop atTop)
    {m i : ℤ} (hm : 0 ≤ m) (hi : contactCutTransition e d 0 i) :
    ∃ j, contactArrival e d m i j := by
  have hadj (k : ℕ) : Planar.squareLattice.Adj
      (arrowPath d (contactCutPoint e 0 i) k) (arrowPath d (contactCutPoint e 0 i) (k + 1)) := by
    rw [arrowPath_succ]
    exact hNN _
  obtain ⟨k, hk, hfirst⟩ := exists_contact_first_hit e hadj (ht _)
    (m := m) (by simpa only [arrowPath_zero, contactNormal_cutPoint] using hm)
  exact ⟨_, hi, k, hk, hfirst, rfl⟩

theorem contactArrival_unique_source (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    (hNN : ∀ x, Planar.squareLattice.Adj x (x + d x))
    (ht : ∀ x, Tendsto (fun k => contactNormal e (arrowPath d x k)) atTop atTop)
    {m i j t : ℤ} (hi : contactArrival e d m i t) (hj : contactArrival e d m j t) : i = j := by
  by_contra hne
  obtain ⟨k, hk⟩ := contactArrival_vertex hi
  obtain ⟨l, hl⟩ := contactArrival_vertex hj
  exact disjoint_contactCutTransitions e hNN ht hi.1 hj.1 hne k l (hk.trans hl.symm)

theorem contactDeep_of_contactArrival (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    (hNN : ∀ x, Planar.squareLattice.Adj x (x + d x)) {n : ℕ} {i : ℤ}
    (hi : contactArrival e d (n : ℤ) i 0) : contactDeep d n ((n : ℤ), 0) := by
  obtain ⟨-, k, hk, -, ht⟩ := hi
  have hadj (j : ℕ) : Planar.squareLattice.Adj
      (arrowPath d (contactCutPoint e 0 i) j) (arrowPath d (contactCutPoint e 0 i) (j + 1)) := by
    rw [arrowPath_succ]
    exact hNN _
  have hbound := contactNormal_path_le e hadj k
  rw [arrowPath_zero, contactNormal_cutPoint, zero_add, hk] at hbound
  refine ⟨contactCutPoint e 0 i, k, by omega, ?_⟩
  cases e <;> apply Prod.ext <;>
    simp only [contactNormal, ite_true, Bool.false_eq_true, ite_false] at hk <;>
    omega

theorem measure_contactCutTransition_le_deep {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) Q Q)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) (e : Bool)
    (hNN : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d w x))
    (ht : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (arrowPath (d w) x k)) atTop atTop) (n : ℕ) :
    Q {w | contactCutTransition e (d w) 0 0} ≤ Q {w | contactDeep (d w) n 0} := by
  classical
  let m : Ω → ℤ → ℤ → ℝ≥0∞ := fun w i j =>
    if contactArrival e (d w) (n : ℤ) i j then 1 else 0
  have hm : ∀ i j, Measurable fun w => m w i j := fun i j =>
    Measurable.ite (measurableSet_contactArrival hd e n i j) measurable_const measurable_const
  have hmcov : ∀ z i j : ℤ, ∀ᵐ w ∂Q,
      m (τ (contactCutPoint e 0 z) w) i j = m w (i + z) (j + z) := by
    intro z i j
    filter_upwards [hcov] with w hw
    simp only [m, contactArrival_covariant e z (hw _) n i j]
  have htransport := MassTransport.lintegral_tsum_out_eq_in_ae
    (fun z : ℤ => hτ (contactCutPoint e 0 z)) (fun i j => (hm i j).aemeasurable) hmcov
  let S : Set Ω := {w | contactCutTransition e (d w) 0 0}
  let D : Set Ω := {w | contactDeep (d w) n ((n : ℤ), 0)}
  have hout : ∀ᵐ w ∂Q, ∑' j, m w 0 j = S.indicator 1 w := by
    filter_upwards [hNN, ht] with w hw htw
    by_cases hs : contactCutTransition e (d w) 0 0
    · obtain ⟨j, hj⟩ := exists_contactArrival e hw htw (m := n) (by positivity) hs
      rw [tsum_eq_single j]
      · simp only [m, hj, ite_true, S, Set.indicator, Set.mem_ofPred_eq, hs,
          Pi.one_apply]
      · intro l hlj
        have hn : ¬ contactArrival e (d w) n 0 l :=
          fun hl => hlj (contactArrival_unique_target hl hj)
        exact ite_eq_right hn
    · have hn (j : ℤ) : ¬ contactArrival e (d w) n 0 j := fun h => hs h.1
      simp only [m, hn, ite_false, tsum_zero, S, Set.indicator, Set.mem_ofPred_eq, hs]
  have hin : ∀ᵐ w ∂Q, ∑' i, m w i 0 ≤ D.indicator 1 w := by
    filter_upwards [hNN, ht] with w hw htw
    by_cases hex : ∃ i, contactArrival e (d w) n i 0
    · obtain ⟨i, hi⟩ := hex
      have hdw : w ∈ D := contactDeep_of_contactArrival e hw hi
      rw [tsum_eq_single i]
      · simp only [m, hi, ite_true, Set.indicator_of_mem hdw, Pi.one_apply, le_refl]
      · intro j hji
        have hn : ¬ contactArrival e (d w) n j 0 :=
          fun hj => hji (contactArrival_unique_source e hw htw hj hi)
        exact ite_eq_right hn
    · have hn (i : ℤ) : ¬ contactArrival e (d w) n i 0 := fun h => hex ⟨i, h⟩
      simp only [m, hn, ite_false, tsum_zero]
      exact bot_le
  have hbound : Q S ≤ Q D := by
    calc
      Q S = ∫⁻ w, S.indicator 1 w ∂Q :=
        (lintegral_indicator_one (measurableSet_contactCutTransition hd e 0 0)).symm
      _ = ∫⁻ w, ∑' j, m w 0 j ∂Q := (lintegral_congr_ae hout).symm
      _ = ∫⁻ w, ∑' i, m w i 0 ∂Q := htransport
      _ ≤ ∫⁻ w, D.indicator 1 w ∂Q := lintegral_mono_ae hin
      _ = Q D := lintegral_indicator_one (measurableSet_contactDeep hd n _)
  have hD : Q D = Q {w | contactDeep (d w) n 0} := by
    calc
      Q D = Q (τ ((n : ℤ), 0) ⁻¹' {w | contactDeep (d w) n 0}) := by
        apply measure_congr
        filter_upwards [hcov] with w hw
        exact propext (by
          simpa only [D, Set.mem_preimage, Set.mem_ofPred_eq, zero_add] using
            (contactDeep_covariant (hw ((n : ℤ), 0)) n 0).symm)
      _ = _ := (hτ ((n : ℤ), 0)).measure_preimage
        (measurableSet_contactDeep hd n 0).nullMeasurableSet
  exact hbound.trans_eq hD

/-- Finite ancestry rules out cut transitions, because their positive intensity would produce
arbitrarily long ancestral paths with a fixed positive probability. -/
theorem ae_not_contactCutTransition {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {τ : ℤ × ℤ → Ω → Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) Q Q)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) (e : Bool)
    (hNN : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d w x))
    (ht : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (arrowPath (d w) x k)) atTop atTop)
    (hinj : ∀ᵐ w ∂Q, ∀ x, Function.Injective (arrowPath (d w) x))
    (hfinite : ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite) :
    ∀ᵐ w ∂Q, ∀ i : ℤ, ¬ contactCutTransition e (d w) 0 i := by
  let D : ℕ → Set Ω := fun n => {w | contactDeep (d w) n 0}
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_contactDeep hd n 0
  have hanti : Antitone D := by
    intro n m hnm w hw
    obtain ⟨x, k, hmk, hk⟩ := hw
    exact ⟨x, k, hnm.trans hmk, hk⟩
  have hI : Q (⋂ n, D n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hinj, hfinite] with w hw hf h
    have hev := eventually_not_contactDeep_of_finite hw (hf 0)
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (Set.mem_iInter.mp h n)
  have hlim : Tendsto (fun n => Q (D n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hI] using
      tendsto_measure_iInter_atTop (fun n => (hD n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top Q (D 0)⟩
  have hS : Q {w | contactCutTransition e (d w) 0 0} = 0 := by
    apply le_antisymm ?_ bot_le
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      measure_contactCutTransition_le_deep hτ hd hcov e hNN ht n)
  have h0 : ∀ᵐ w ∂Q, ¬ contactCutTransition e (d w) 0 0 :=
    measure_eq_zero_iff_ae_notMem.mp hS
  rw [ae_all_iff]
  intro i
  filter_upwards [(hτ (contactCutPoint e 0 i)).quasiMeasurePreserving.ae h0, hcov]
    with w hw hc
  have he := contactCutTransition_covariant e (hc (contactCutPoint e 0 i)) 0 0
  simp only [contactNormal_cutPoint, zero_add, contactCutPoint_snd] at he
  exact fun h => hw (he.mpr h)

end AhlbergHoffman.A2.PartA
