/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxMeasurable
public import AhlbergHoffman.A2.PartA.FixedSlope.WitnessAux
public import AhlbergHoffman.A2.Shape.ShiftAction
public import AhlbergHoffman.A2.Core

/-!
# Zero-one law for the nonemptiness of `𝒪_J`

Given the dichotomy "empty at every root or infinite at every root" (taken as a
hypothesis), ergodicity shows that almost surely `𝒪_J` is empty at every root, or almost surely nonempty
at every root.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem zero_one_gap_nonempty (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Z2 → ℕ → Z2} (hGa : IsCoalescingFamily P Ga) (hGb : IsCoalescingFamily P Gb)
    (hB : ∀ᵐ ω ∂P, (∀ x : Z2, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : Z2, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite) :
    (∀ᵐ ω ∂P, ∀ x : Z2, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ᵐ ω ∂P, ∀ x : Z2, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) := by
  classical
  let Ne : Config → Z2 → Prop := fun ω x => ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)
  let A : Set Config := {ω | Ne ω 0}
  have hmet := ae_isMetricConfig P hP
  -- shift covariance of nonemptiness
  have hshift : ∀ᵐ ω ∂P, ∀ z : Z2, Ne (latticeShift z ω) 0 ↔ Ne ω z := by
    have hall : ∀ᵐ ω ∂P, ∀ z : Z2, (∀ x, Ga (latticeShift z ω) x = fun k => Ga ω (x + z) k - z) ∧
        (∀ x, Gb (latticeShift z ω) x = fun k => Gb ω (x + z) k - z) := by
      filter_upwards [hGa.2.2.1, hGb.2.2.1] with ω h1 h2 z
      exact ⟨fun x => h1 x z, fun x => h2 x z⟩
    filter_upwards [hmet, hall, hGa.2.1, hGb.2.1] with ω hω hcov hAr hBr z
    obtain ⟨hca, hcb⟩ := hcov z
    constructor
    · rintro ⟨g, hg, he⟩
      have hgz : (fun k => g k + z) ∈ rays ω z := by
        simpa using theoremC_mem_rays_latticeShift_iff.1 hg
      refine ⟨fun k => g k + z, hgz, ?_⟩
      rw [hca, hcb] at he
      simp only [zero_add] at he
      have := theoremC_endsCCW_shift_iff hω (z := z) (hAr z) (hBr z) hgz
      simp only [add_sub_cancel_right] at this
      exact this.1 he
    · rintro ⟨g, hg, he⟩
      refine ⟨fun k => g k - z, ?_, ?_⟩
      · rw [theoremC_mem_rays_latticeShift_iff]
        simpa using hg
      · rw [hca, hcb]
        simp only [zero_add]
        have := theoremC_endsCCW_shift_iff hω (z := z) (hAr z) (hBr z) hg
        exact this.2 he
  -- measurability of the set `A` up to a null set
  have hE : MeasurableSet {p : Config × (ℕ → Z2) | p.2 ∈ rays p.1 (p.2 0) ∧ p.2 0 = 0 ∧
      EndsCCW (Ga p.1 0) p.2 (Gb p.1 0)} := by
    have h0 : ∀ G : Config → Z2 → ℕ → Z2, Measurable G →
        Measurable fun p : Config × (ℕ → Z2) => G p.1 0 :=
      fun G hG => ((measurable_pi_apply 0).comp hG).comp measurable_fst
    have hends := measurableSet_endsCCW (h0 Ga hGa.1) (measurable_snd (α := Config)) (h0 Gb hGb.1)
    have hz : MeasurableSet {p : Config × (ℕ → Z2) | p.2 0 = 0} :=
      measurableSet_eq_fun (((measurable_pi_apply 0).comp measurable_snd)) measurable_const
    exact measurableSet_isRay.inter (hz.inter hends)
  have hnull : NullMeasurableSet A P := by
    have := (exists_aemeasurable_fixed_witness P _ hE (Y := ℕ → Z2)).1
    convert this using 2
    ext ω
    simp only [Ne, mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg, he⟩
      have h0 := hg.1
      refine ⟨g, ?_, h0, he⟩
      rw [h0]
      exact hg
    · rintro ⟨g, hg, h0, he⟩
      refine ⟨g, ?_, he⟩
      rw [h0] at hg
      exact hg
  -- independence of the root
  have hroot : ∀ᵐ ω ∂P, ∀ x : Z2, Ne ω x ↔ Ne ω 0 := by
    filter_upwards [hB] with ω h x
    rcases h with h | h
    · constructor
      · rintro ⟨g, hg, he⟩; exact (h x g hg he).elim
      · rintro ⟨g, hg, he⟩; exact (h 0 g hg he).elim
    · constructor
      · intro _
        obtain ⟨g, hg⟩ := (h 0).nonempty
        exact ⟨g, hg.1, hg.2⟩
      · intro _
        obtain ⟨g, hg⟩ := (h x).nonempty
        exact ⟨g, hg.1, hg.2⟩
  obtain ⟨A', hA'm, hA'⟩ : ∃ A' : Set Config, MeasurableSet A' ∧ A' =ᵐ[P] A :=
    ⟨toMeasurable P A, measurableSet_toMeasurable P A, hnull.toMeasurable_ae_eq⟩
  have hinv : ∀ z : Z2, (A'.indicator (fun _ => (1 : ℝ))) ∘ latticeShift z =ᵐ[P]
      A'.indicator (fun _ => (1 : ℝ)) := by
    intro z
    have hq := (hP.ergodic.1 z).quasiMeasurePreserving
    have h1 : ∀ᵐ ω ∂P, latticeShift z ω ∈ A' ↔ latticeShift z ω ∈ A :=
      hq.ae (Filter.eventuallyEqSet_iff.1 hA')
    have h2 : ∀ᵐ ω ∂P, latticeShift z ω ∈ A ↔ ω ∈ A := by
      filter_upwards [hshift, hroot] with ω h h' using (h z).trans (h' z)
    have h3 : ∀ᵐ ω ∂P, ω ∈ A' ↔ ω ∈ A := Filter.eventuallyEqSet_iff.1 hA'
    filter_upwards [h1, h2, h3] with ω a b c
    have : latticeShift z ω ∈ A' ↔ ω ∈ A' := a.trans (b.trans c.symm)
    simp only [Function.comp, Set.indicator_apply, this]
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_latticeShift hP.ergodic
    (measurable_const.indicator hA'm) hinv
  have h3 : ∀ᵐ ω ∂P, ω ∈ A' ↔ ω ∈ A := Filter.eventuallyEqSet_iff.1 hA'
  by_cases hc1 : c = 1
  · right
    filter_upwards [hc, h3, hroot] with ω h h' hr x
    have : ω ∈ A' := by
      by_contra hn
      simp [hn, hc1] at h
    exact (hr x).2 (h'.1 this)
  · by_cases hc0 : c = 0
    · left
      filter_upwards [hc, h3, hB] with ω h h' hb x g hg he
      have hn : ω ∉ A' := by
        intro hm
        simp [hm, hc0] at h
      rcases hb with hb | hb
      · exact hb x g hg he
      · obtain ⟨g0, hg0⟩ := (hb 0).nonempty
        exact hn (h'.2 ⟨g0, hg0.1, hg0.2⟩)
    · exfalso
      obtain ⟨ω, hω⟩ := hc.exists
      by_cases hm : ω ∈ A'
      · simp [hm] at hω; exact hc1 hω.symm
      · simp [hm] at hω; exact hc0 hω.symm

end AhlbergHoffman.A2.PartA
