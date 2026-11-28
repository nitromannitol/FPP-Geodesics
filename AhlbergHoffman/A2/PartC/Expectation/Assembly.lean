/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.CountScheme
public import AhlbergHoffman.A2.PartC.Expectation.Directions
public import AhlbergHoffman.A2.PartC.Expectation.GeomMinorArcs
public import AhlbergHoffman.A2.PartC.BracketAux.Geometry
public import AhlbergHoffman.A2.PartC.Expectation.Spacing

/-! # The expectation case from the two schemes -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open MeasureTheory Filter
open scoped Topology ENNReal Classical

theorem expectationAsm_mem_contactArc (μ : PlaneNorm) {x : Plane} (hx : ‖x‖ = 1)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportSet μ ((μ.1 x)⁻¹ • x)) : x ∈ contactArc μ r := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hm : μ.1 x ≠ 0 := fun h => hx0 (μ.2 x h)
  refine ⟨hx, ?_⟩
  have := hr.2
  rw [map_smul, smul_eq_mul] at this
  field_simp at this
  exact this.symm

theorem expectationAsm_transverse (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hcase : us = -vs ∨
      (us ≠ -vs ∧ (∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)))) :
    ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ bracketPairing ξ us < 0 ∧ 0 < bracketPairing ξ vs := by
  have hrot := fun x => (isShapeNorm_symmetric P hP.symmetric hμ x).1
  rcases hcase with h | ⟨-, r, hr1, hr2⟩
  · obtain ⟨r, hr⟩ := hav.1.2.nonempty
    have hc := expectationAsm_mem_contactArc μ hvs hr
    obtain ⟨A, -, -, -, hw, -, ξ, hξ, hpos⟩ := expectationGeom_arc_of_contactArc hrot hr.1 hc
    have h1 := hpos vs hw
    refine ⟨ξ, hξ, ?_, h1⟩
    have : bracketPairing ξ us = -bracketPairing ξ vs := by
      simp only [bracketPairing, h]; simp; ring
    rw [this]; exact neg_neg_of_pos h1
  · have hc := expectationAsm_mem_contactArc μ hvs hr2
    have hc' : -us ∈ contactArc μ (-r) := by
      have := expectationAsm_mem_contactArc μ hus hr1
      refine ⟨by simpa using hus, ?_⟩
      have h2 := this.2
      simp only [neg_apply, map_neg, map_neg_eq_map, neg_neg]
      linarith
    obtain ⟨A, -, -, -, hw, hsub, ξ, hξ, hpos⟩ := expectationGeom_arc_of_contactArc hrot hr2.1 hc
    have h1 := hpos vs hw
    have h2 := hpos (-us) (hsub hc')
    refine ⟨ξ, hξ, ?_, h1⟩
    simp only [PiLp.neg_apply] at h2
    unfold bracketPairing
    linarith

theorem expectation_case_remaining_of_schemes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hcase : us = -vs ∨
      (us ≠ -vs ∧ (∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) ∧
        Tendsto (fun k => ‖toPlane (u k)‖ / ‖toPlane (v k)‖) atTop (𝓝 0)))
    (h3 : ∀ {ξ : ℤ × ℤ}, IsPrimitiveVec ξ → bracketPairing ξ us < 0 →
      0 < bracketPairing ξ vs → ∀ {ε : ℝ}, 0 < ε →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ M : ℕ, ∃ I : Fin M → ℕ → Set Config,
        (∀ i k, MeasurableSet (I i k)) ∧
        (∃ d : ℕ → ℝ≥0∞, Tendsto d atTop (𝓝 0) ∧
          ∀ k (i : Fin M), P {ω | 0 ∈ geoSet ω (u k) (v k)} ≤
            P (I i k) + (ENNReal.ofReal (2 * ε) + d k)) ∧
        ∀ k (i : Fin M), ∀ ω ∈ I i k,
          expectationTransverseShift ξ ℓ i ∈ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i) ∧
            ∀ j : Fin M, j ≠ i → expectationTransverseShift ξ ℓ j ∉ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i))
    (h4 : ∀ {w : Plane}, ‖w‖ = 1 → Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 w) →
      Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop →
      IsActiveCorner P μ ((μ.1 w)⁻¹ • w) → ∀ {ε : ℝ}, 0 < ε →
      ∀ (ξ : ℤ × ℤ) (ℓ M : ℕ) (I : Fin M → ℕ → Set Config),
      (∀ k (i : Fin M), ∀ ω ∈ I i k,
        expectationTransverseShift ξ ℓ i ∈ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i) ∧
          ∀ j : Fin M, j ≠ i → expectationTransverseShift ξ ℓ j ∉ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i)) →
      ∃ (E : ℕ → Set Config) (F : Fin M → ℕ → Set Config),
        (∀ k, MeasurableSet (E k)) ∧ (∀ i k, MeasurableSet (F i k)) ∧
        (∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ k, P (E k)ᶜ ≤ ENNReal.ofReal ε + e k) ∧
        (∀ᶠ k in atTop, ∀ᵐ ω ∂P,
        (Finset.univ.filter fun i => ω ∈ I i k ∧ ω ∈ E k ∧ ω ∉ F i k).card ≤ 36) ∧
        ∀ i, Tendsto (fun k => P (F i k)) atTop (𝓝 0)) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) := by
  obtain ⟨ξ, hξ, hξu, hξv⟩ := expectationAsm_transverse P hP μ hμ hus hvs hav
    (hcase.imp_right fun h => ⟨h.1, h.2.1⟩)
  have hlim : Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 vs) ∧
      Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop := by
    rcases hcase with h | ⟨-, -, hr⟩
    · exact expectation_displacement_limits_of_opposite u v huv hvs (by rw [← h]; exact hu) hv
    · exact expectation_displacement_limits_of_ratio_zero u v huv hvs hu hv hr
  refine expectation_tendsto_zero_of_count_scheme P _ ?_
  intro ε hε hε1
  obtain ⟨ℓ, -, hℓ⟩ := h3 hξ hξu hξv hε
  refine ⟨⌊36 / ε⌋₊ + 1, by push_cast; exact Nat.lt_floor_add_one _, ?_⟩
  obtain ⟨I, hIm, ⟨d, hd, hdb⟩, hI⟩ := hℓ (⌊36 / ε⌋₊ + 1)
  obtain ⟨E, F, hE, hF, ⟨e', he', hEb⟩, hcard, hFt⟩ :=
    h4 hvs hlim.1 hlim.2 hav hε ξ ℓ _ I hI
  refine ⟨I, F, E, fun k => d k + e' k, by simpa using hd.add he', hIm, hF, hE, ?_, ?_, hFt, hcard⟩
  · intro i k
    calc _ ≤ P (I i k) + (ENNReal.ofReal (2 * ε) + d k) := hdb k i
      _ = P (I i k) + ENNReal.ofReal (2 * ε) + d k := by rw [add_assoc]
      _ ≤ _ := by
        gcongr
        simp
  · intro k
    refine (hEb k).trans ?_
    gcongr
    simp

end AhlbergHoffman.A2.PartC
