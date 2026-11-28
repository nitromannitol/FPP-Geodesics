/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Transfer

/-! # Velocity of a single bigeodesic invariant under one lattice translation

The transversal occupation measure is finite by A2 (vi). Its oriented successor preserves
that finite measure. Two-sided Birkhoff gives opposite velocities, the shape estimate and
positive passage times exclude zero speed, and recurrence of the transverse integer mark
eliminates the component normal to the invariant translation.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

universe u

namespace AhlbergHoffman.A2.PartC

theorem ae_velocity_of_single_line {Ω : Type u} [MeasurableSpace Ω] (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {σ : Ω → Ω} (hσ : MeasurePreserving σ Q Q)
    {π : Ω → Config} (hπ : Measurable π) (hac : Q.map π ≪ P)
    (hπσ : ∀ w, π (σ w) = latticeShift (rotZ ξ) (π w))
    {L : Ω → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    (hLcov : ∀ w x, x ∈ L (σ w) ↔ x + rotZ ξ ∈ L w)
    (hsingle : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ L w = range ℓ) :
    ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ L w = range ℓ ∧
      ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 (c • toPlane (rotZ ξ))) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop
          (𝓝 (-(c • toPlane (rotZ ξ)))) := by
  obtain ⟨ζ, hζ⟩ := RowVelocity.exists_dotZ_eq_one hξ
  let f := RowVelocity.stateCode π L
  have hfm : Measurable f := RowVelocity.measurable_stateCode hπ hLm
  let ν := Q.map f
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = Q.map f from rfl, Measure.map_apply hfm MeasurableSet.univ, preimage_univ, measure_univ]
  have hν : MeasurePreserving (RowVelocity.stateShift (rotZ ξ)) ν ν :=
    RowVelocity.measurePreserving_stateCode_shift hσ hπ hLm hπσ hLcov
  have hνac : ν.map Prod.fst ≪ P := by
    change (Q.map f).map Prod.fst ≪ P
    rw [Measure.map_map measurable_fst hfm]
    exact hac
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    ae_of_ae_map hπ.aemeasurable (hac.ae_le (ae_isMetricConfig P hP))
  have hgood : ∀ᵐ s ∂ν, s ∈ RowVelocity.goodState :=
    RowVelocity.ae_stateCode_good hπ hLm hmetric hsingle
  have hm := RowVelocity.transversal_mass_ne_top P hP hσ hπ hac hLm hζ hLcov hsingle
  have hmass : ∑' a : ℤ, ν {s | a • ζ ∈ RowVelocity.occupied s} ≠ ∞ := by
    have he (a : ℤ) : ν {s | a • ζ ∈ RowVelocity.occupied s} = Q {w | a • ζ ∈ L w} := by
      have hset : MeasurableSet {s : RowVelocity.LineState | a • ζ ∈ RowVelocity.occupied s} :=
        measurableSet_eq_fun ((measurable_pi_apply (a • ζ)).comp measurable_snd) measurable_const
      rw [show ν = Q.map f from rfl, Measure.map_apply hfm hset]
      congr 1
      ext w
      change a • ζ ∈ RowVelocity.occupied (RowVelocity.stateCode π L w) ↔ a • ζ ∈ L w
      rw [RowVelocity.occupied_stateCode]
    simp_rw [he]
    exact hm
  have hv := RowVelocity.ae_velocity_coded P hP hξ hζ hν hνac hgood hmass
  have hback := ae_of_ae_map hfm.aemeasurable hv
  filter_upwards [hback] with w hw
  rcases hw with he | ⟨ℓ, hℓ, hset, c, hc, hf, hb⟩
  · exact Or.inl ((RowVelocity.occupied_stateCode π L w).symm.trans he)
  · exact Or.inr ⟨ℓ, hℓ, (RowVelocity.occupied_stateCode π L w).symm.trans hset, c, hc, hf, hb⟩

end AhlbergHoffman.A2.PartC
