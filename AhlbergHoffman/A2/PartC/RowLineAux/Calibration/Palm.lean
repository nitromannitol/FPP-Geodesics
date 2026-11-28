/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Calibration.Exclusion
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Palm

/-! # Exclusion of the finite transversal occupation measure -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.RowCalibration

theorem ae_empty_coded (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ν : Measure RowVelocity.LineState} [IsProbabilityMeasure ν] {ξ ζ : ℤ × ℤ}
    (hξ : IsPrimitiveVec ξ) (hζ : dotZ ξ ζ = 1)
    (hν : MeasurePreserving (RowVelocity.stateShift (rotZ ξ)) ν ν)
    (hac : ν.map Prod.fst ≪ P) (hg : ∀ᵐ s ∂ν, s ∈ RowVelocity.goodState)
    (hmass : ∑' a : ℤ, ν {s | a • ζ ∈ RowVelocity.occupied s} ≠ ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {Gp Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {rp rm : Plane →L[ℝ] ℝ}
    (hGp : IsCanonicalFamily P Gp rp) (hGm : IsCanonicalFamily P Gm rm)
    (hrp : rp (toPlane (rotZ ξ)) = μ.1 (toPlane (rotZ ξ)))
    (hrm : rm (-toPlane (rotZ ξ)) = μ.1 (-toPlane (rotZ ξ)))
    (hfinp : ∀ᵐ ω ∂P, ∀ y, (ancestors (Gp ω) y).Finite)
    (hfinm : ∀ᵐ ω ∂P, ∀ y, (ancestors (Gm ω) y).Finite)
    (hA06 : ∀ ω : Config, IsMetricConfig ω →
      ∀ (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
        (∀ x, H x ∈ rays ω x) → (∀ x y, Coalesce (H x) (H y)) →
        IsBusemann ω (H 0) B → ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    (hzero : ∀ (Q' : Measure RowVelocity.PalmData) [IsFiniteMeasure Q']
      (S : RowVelocity.PalmData → RowVelocity.PalmData), MeasurePreserving S Q' Q' →
      ∀ d : RowVelocity.PalmData → ℝ, Measurable d → (∀ a, 0 ≤ d a) →
        (∀ᵐ a ∂Q', Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          ∑ j ∈ Finset.range n, d (S^[j] a)) atTop (𝓝 0)) → ∀ᵐ a ∂Q', d a = 0) :
    ∀ᵐ s ∂ν, RowVelocity.occupied s = ∅ := by
  obtain ⟨H, hHm, hHfull, hHg, hHi⟩ := RowVelocity.exists_invariant_good hν hg
  let Q := RowVelocity.palmMeasure ν ζ H
  have : IsFiniteMeasure Q := RowVelocity.palmMeasure_finite hHm hmass
  let S := RowVelocity.successorEquiv hζ hHm hHg hHi
  have hS : MeasurePreserving S Q Q := RowVelocity.measurePreserving_successor hζ hν hHm hHg hHi
  have hEm := RowVelocity.measurableSet_occupiedData ζ hHm
  have hgeo : ∀ᵐ d ∂Q, IsBigeodesic (RowVelocity.rootEnv ζ d) (RowVelocity.rootPath ζ H d) := by
    filter_upwards [ae_restrict_mem hEm] with d hd
    exact RowVelocity.rootPath_geodesic hHg hd
  have henvac := RowVelocity.rootEnv_absolutelyContinuous hP.ergodic.1 hac ζ (H := H)
  have hp := ae_no_calibrated_velocity P hP S hS (RowVelocity.rootEnv ζ)
    (RowVelocity.measurable_rootEnv ζ) henvac (RowVelocity.rootPath ζ H)
    (RowVelocity.measurable_rootPath ζ hHm) (RowVelocity.rootPath_zero hHg) hgeo
    (RowVelocity.rootPath_move hζ hHg hHi) (RowVelocity.rootEnv_move hζ)
    μ hμ hGp hfinp hA06 (hzero Q S hS)
  have hm := ae_no_calibrated_velocity P hP S hS (RowVelocity.rootEnv ζ)
    (RowVelocity.measurable_rootEnv ζ) henvac (RowVelocity.rootPath ζ H)
    (RowVelocity.measurable_rootPath ζ hHm) (RowVelocity.rootPath_zero hHg) hgeo
    (RowVelocity.rootPath_move hζ hHg hHi) (RowVelocity.rootEnv_move hζ)
    μ hμ hGm hfinm hA06 (hzero Q S hS)
  have hv := RowVelocity.ae_parallel_velocity P hP hξ S hS (RowVelocity.rootEnv ζ)
    (RowVelocity.measurable_rootEnv ζ) henvac (RowVelocity.rootPath ζ H)
    (RowVelocity.measurable_rootPath ζ hHm) (RowVelocity.rootPath_zero hHg) hgeo
    (RowVelocity.rootPath_move hζ hHg hHi) (RowVelocity.rootEnv_move hζ)
    (fun d => d.2.1) measurable_snd.fst (RowVelocity.mark_move ξ ζ H)
  have hfalse : ∀ᵐ d ∂Q, False := by
    filter_upwards [hp, hm, hv] with d hpd hmd hd
    obtain ⟨c, hc, hf, -⟩ := hd
    rcases lt_trichotomy c 0 with hcneg | rfl | hcpos
    · apply hmd (c • toPlane (rotZ ξ)) _ hf
      have he : c • toPlane (rotZ ξ) = (-c) • (-toPlane (rotZ ξ)) := by
        simp only [smul_neg, neg_smul, neg_neg]
      rw [he]
      simpa only [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (neg_pos.2 hcneg)] using congrArg (fun t => (-c) * t) hrm.symm
    · exact hc rfl
    · apply hpd (c • toPlane (rotZ ξ)) _ hf
      simpa only [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos hcpos] using congrArg (fun t => c * t) hrp.symm
  have ha := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hEm).1 hfalse)
  have ht : ∀ᵐ s ∂ν, ∀ a : ℤ, s ∈ H → a • ζ ∉ RowVelocity.occupied s := by
    filter_upwards [ha] with s hs a hsH hx
    exact Measure.ae_count_iff.1 hs (a, true) ⟨hsH, hx⟩
  have hall := ae_all_iff.2 fun j : ℤ =>
    (RowVelocity.measurePreserving_stateShift_zsmul hν j).quasiMeasurePreserving.ae ht
  filter_upwards [hall, hHfull] with s hs hsH
  apply eq_empty_iff_forall_notMem.2
  intro x hx
  let a := dotZ ξ x
  let j := RowVelocity.parallelCoord ζ x
  have hxdec : x = a • ζ + j • rotZ ξ := RowVelocity.decompose hζ x
  have hx' : a • ζ ∈ RowVelocity.occupied (RowVelocity.stateShift (j • rotZ ξ) s) :=
    (RowVelocity.occupied_stateShift _ _ _).2 (hxdec ▸ hx)
  exact hs j a ((hHi j s).2 hsH) hx'

end AhlbergHoffman.A2.PartC.RowCalibration
