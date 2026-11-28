/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Calibration.Averages
public import AhlbergHoffman.A2.PartC.RowLineAux.Calibration.Palm
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity

/-! # Calibration of a single line invariant under the transverse translation

The finite transversal occupation measure and its preserving successor are the ones used in
the velocity proof. For each of the two fixed canonical families, the bounded calibration
defect has zero average on its calibrated velocities. The supplied averaging implication
then makes every edge tight, contradicting finite ancestry.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

universe u

namespace AhlbergHoffman.A2.PartC

theorem ae_single_line_empty_of_velocity {Ω : Type u} [MeasurableSpace Ω] (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {σ : Ω → Ω} (hσ : MeasurePreserving σ Q Q)
    {π : Ω → Config} (hπ : Measurable π) (hac : Q.map π ≪ P)
    (hπσ : ∀ w, π (σ w) = latticeShift (rotZ ξ) (π w))
    {L : Ω → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    (hLcov : ∀ w x, x ∈ L (σ w) ↔ x + rotZ ξ ∈ L w)
    (hvel : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ L w = range ℓ ∧
      ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 (c • toPlane (rotZ ξ))) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop
          (𝓝 (-(c • toPlane (rotZ ξ)))))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {Gp Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {rp rm : Plane →L[ℝ] ℝ}
    (hGp : IsCanonicalFamily P Gp rp) (hGm : IsCanonicalFamily P Gm rm)
    (hrp : rp (toPlane (rotZ ξ)) = μ.1 (toPlane (rotZ ξ)))
    (hrm : rm (-toPlane (rotZ ξ)) = μ.1 (-toPlane (rotZ ξ)))
    (hfinp : ∀ᵐ ω ∂P, ∀ y, (ancestors (Gp ω) y).Finite)
    (hfinm : ∀ᵐ ω ∂P, ∀ y, (ancestors (Gm ω) y).Finite)
    (hA06 : ∀ ω : Config, IsMetricConfig ω → ∀ (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ x, H x ∈ rays ω x) → (∀ x y, Coalesce (H x) (H y)) → IsBusemann ω (H 0) B →
        ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    (hA07 : ∀ {α : Type u} [MeasurableSpace α] (Q' : Measure α) [IsProbabilityMeasure Q']
      (S : α → α), MeasurePreserving S Q' Q' →
      ∀ d : α → ℝ, Measurable d → (∀ a, 0 ≤ d a) →
        (∀ᵐ a ∂Q', Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d (S^[j] a)) atTop
          (𝓝 0)) → ∀ᵐ a ∂Q', d a = 0) :
    ∀ᵐ w ∂Q, L w = ∅ := by
  have hsingle : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ,
      IsBigeodesic (π w) ℓ ∧ L w = range ℓ := by
    filter_upwards [hvel] with w hw
    rcases hw with he | ⟨ℓ, hℓ, hset, -⟩
    · exact Or.inl he
    · exact Or.inr ⟨ℓ, hℓ, hset⟩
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
  have he := RowCalibration.ae_empty_coded P hP hξ hζ hν hνac hgood hmass μ hμ
    hGp hGm hrp hrm hfinp hfinm hA06
    (fun Q' _ S hS d hd hd0 havg =>
      RowCalibration.ae_zero_of_finite_average hA07 Q' S hS d hd hd0 havg)
  have hback := ae_of_ae_map hfm.aemeasurable he
  filter_upwards [hback] with w hw
  exact (RowVelocity.occupied_stateCode π L w).symm.trans hw

end AhlbergHoffman.A2.PartC
