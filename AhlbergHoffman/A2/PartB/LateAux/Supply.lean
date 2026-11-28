/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Roots

/-!
# Good sources near every sufficiently distant point

The full-group ergodic input in the late-witness lemma. Finite unions of translates
of a positive event cover all but an arbitrarily small probability. The box
ergodic theorem bounds the density of uncovered sites, and the deterministic
counting lemma `R418.exists_good_near` supplies a covered site near every
sufficiently distant point. Its covering translate is only a bounded distance
away. This proves the source supply needed in scaled polygons without
assuming ergodicity of an individual translation.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.Late

open Classical in
/-- Finitely many translates of a positive event leave arbitrarily small uncovered probability. -/
theorem exists_box_shifts_measure_compl_lt {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {A : Set Config}
    (hA : MeasurableSet A) (hpos : 0 < P A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, P {ω | ∀ z ∈ Shape.box N, latticeShift z ω ∉ A} < ε := by
  let E : Set Config := {ω | ∃ z : ℤ × ℤ, latticeShift z ω ∈ A}
  have hEm : MeasurableSet E := by
    simp only [E, ofPred_exists]
    exact MeasurableSet.iUnion fun z => hA.preimage (measurable_latticeShift z)
  have hEinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' E = E := by
    intro z
    ext ω
    change (∃ w, latticeShift w (latticeShift z ω) ∈ A) ↔
      ∃ w, latticeShift w ω ∈ A
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨z + w, by rwa [latticeShift_latticeShift] at hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨w - z, ?_⟩
      rw [latticeShift_latticeShift, show z + (w - z) = w by abel]
      exact hw
  have hEpos : 0 < P E := lt_of_lt_of_le hpos (measure_mono fun ω hω =>
    (show ω ∈ E from ⟨0, by simpa only [latticeShift_zero] using hω⟩))
  have hE : P E = 1 := (hP.2 E hEm hEinv).resolve_left (ne_of_gt hEpos)
  let B : ℕ → Set Config := fun N => {ω | ∀ z ∈ Shape.box N, latticeShift z ω ∉ A}
  have hBm : ∀ N, MeasurableSet (B N) := by
    intro N
    simp only [B, ofPred_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _hz : z ∈ Shape.box N =>
      hA.compl.preimage (measurable_latticeShift z)
  have hanti : Antitone B := by
    intro a b hab ω hω z hz
    apply hω z
    simp only [Shape.box, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    omega
  have hinter : (⋂ N, B N) = Eᶜ := by
    ext ω
    simp only [mem_iInter, B, mem_ofPred_eq, mem_compl_iff, E]
    constructor
    · intro h ⟨z, hz⟩
      exact h (Shape.supNorm z) z (Shape.mem_box le_rfl) hz
    · intro h N z _ hz
      exact h ⟨z, hz⟩
  have hnull : P (⋂ N, B N) = 0 := by
    rw [hinter, measure_compl hEm (measure_ne_top P E), hE, measure_univ, tsub_self]
  have htend := tendsto_measure_iInter_atTop (μ := P)
    (fun N => (hBm N).nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
  rw [hnull] at htend
  exact (htend.eventually (gt_mem_nhds hε)).exists

open Classical in
/-- Good sources occur within every prescribed relative distance of every sufficiently distant point. -/
theorem ae_exists_good_near {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {A : Set Config}
    (hA : MeasurableSet A) (hpos : 0 < P A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ x : ℤ × ℤ in cofinite, ∃ v : ℤ × ℤ,
      latticeShift v ω ∈ A ∧
      (Shape.supNorm (v - x) : ℝ) ≤ δ * Shape.supNorm x := by
  let η := min 1 (δ / 2)
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηδ : η ≤ δ / 2 := min_le_right _ _
  let θ := η ^ 2 / 50
  have hθ : 0 < θ := by positivity
  obtain ⟨K, hK⟩ := exists_box_shifts_measure_compl_lt hP hA hpos
    (ENNReal.ofReal_pos.mpr hθ)
  let B : Set Config := {ω | ∀ z ∈ Shape.box K, latticeShift z ω ∉ A}
  have hBm : MeasurableSet B := by
    simp only [B, ofPred_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _hz : z ∈ Shape.box K =>
      hA.compl.preimage (measurable_latticeShift z)
  have hBθ : P.real B < θ := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top P B) ENNReal.ofReal_ne_top).mpr hK
    simpa only [Measure.real, ENNReal.toReal_ofReal hθ.le] using h
  filter_upwards [ae_eventually_card_filter_le_of_ergodic hP hBm hBθ] with ω ⟨r₀, hr₀⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (((K : ℝ) + 1) / η)
  filter_upwards [(Shape.box (max r₀ N)).finite_toSet.compl_mem_cofinite] with x hx
  have hxnorm : max r₀ N < Shape.supNorm x := by
    by_contra h
    exact hx (Shape.mem_box (Nat.le_of_not_gt h))
  have hxN : (N : ℝ) ≤ Shape.supNorm x := by
    exact_mod_cast (le_max_right r₀ N).trans hxnorm.le
  have hηx : (K : ℝ) + 1 ≤ η * Shape.supNorm x :=
    (div_le_iff₀' hη).mp (hN.trans hxN)
  have hcount : 25 * θ < η ^ 2 := by
    dsimp [θ]
    nlinarith only [sq_pos_of_pos hη]
  obtain ⟨p, hp, hpx⟩ := R418.exists_good_near (bad := fun p => latticeShift p ω ∈ B)
    hη1 hcount hr₀ (x := x)
    (by linarith only [hηx, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) (by omega)
  change ¬ (∀ z ∈ Shape.box K, latticeShift z (latticeShift p ω) ∉ A) at hp
  push Not at hp
  obtain ⟨z, hz, hgood⟩ := hp
  refine ⟨p + z, ?_, ?_⟩
  · rwa [latticeShift_latticeShift] at hgood
  · have hzK : Shape.supNorm z ≤ K := by
      simp only [Shape.box, Finset.mem_product, Finset.mem_Icc] at hz
      simp only [Shape.supNorm, max_le_iff]
      omega
    have hsum : Shape.supNorm (p + z - x) ≤ Shape.supNorm (p - x) + K := by
      rw [show p + z - x = (p - x) + z by abel]
      exact (R418.supNorm_add_le _ _).trans (Nat.add_le_add_left hzK _)
    have hsum' : (Shape.supNorm (p + z - x) : ℝ) ≤ Shape.supNorm (p - x) + K := by
      exact_mod_cast hsum
    have hmul := mul_le_mul_of_nonneg_right hηδ (Nat.cast_nonneg (Shape.supNorm x) :
      (0 : ℝ) ≤ Shape.supNorm x)
    linarith only [hsum', hpx, hηx, hmul]

/-- Completed-measurable events also supply actual good sources, by a measurable subset. -/
theorem ae_exists_good_near_of_nullMeasurableSet {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {A : Set Config}
    (hA : NullMeasurableSet A P) (hpos : 0 < P A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ x : ℤ × ℤ in cofinite, ∃ v : ℤ × ℤ,
      latticeShift v ω ∈ A ∧
      (Shape.supNorm (v - x) : ℝ) ≤ δ * Shape.supNorm x := by
  obtain ⟨A', hsub, hAm, hAe⟩ := hA.exists_measurable_subset_ae_eq
  have hpos' : 0 < P A' := by rwa [measure_congr hAe]
  filter_upwards [ae_exists_good_near hP hAm hpos' hδ] with ω hω
  filter_upwards [hω] with x ⟨v, hv, hnear⟩
  exact ⟨v, hsub hv, hnear⟩

end AhlbergHoffman.A2.PartB.Late
