/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.FiniteSquareAvoidance
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.UniformAvoidanceAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.UniformAvoidanceAuxLimit

/-!
# Uniform exact avoidance ((9.3) with `M = 0`)

Source: Part I, Sections 9 and 10 ((9.3) at M = 0; the quantity α_R of Section 10).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Uniform exact avoidance ((9.3) with `M = 0`)** (Part I, Section 9). Under A1, the supremum over terminals
`|z| ≥ R` of the probability that some start `|b| ≥ R` has the origin on a geodesic to `z` (zero excess through `0`)
tends to zero as `R → ∞`. -/
theorem tendsto_iSup_measure_passExcess_nonpos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    Tendsto (fun R : ℕ => ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖},
      P {ω | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0}) atTop (𝓝 0) := by
  classical
  -- `a R` is the supremum of the statement; it is nonincreasing in `R`
  set a : ℕ → ℝ≥0∞ := fun R => ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖},
      P {ω | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} with ha
  have hanti : Antitone a := by
    intro R R' hRR'
    refine iSup₂_le fun z hz => ?_
    have hz' : z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖} :=
      (Nat.cast_le.2 hRR').trans (show (R' : ℝ) ≤ ‖toPlane z‖ from hz)
    refine le_iSup₂_of_le z hz' (measure_mono ?_)
    rintro ω ⟨b, hb, hexc⟩
    exact ⟨b, (Nat.cast_le.2 hRR').trans hb, hexc⟩
  suffices hL : ⨅ R, a R = 0 by
    have := tendsto_atTop_iInf hanti
    rwa [hL] at this
  by_contra hne
  -- a violating sequence of deterministic terminals
  obtain ⟨c, hc0, hcL⟩ := exists_between (pos_iff_ne_zero.2 hne)
  have hex : ∀ R : ℕ, ∃ z : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane z‖ ∧
      c < P {ω | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} := by
    intro R
    have h1 : c < a R := hcL.trans_le (iInf_le a R)
    simpa only [ha, lt_iSup_iff, Set.mem_ofPred_eq, exists_prop] using h1
  choose z hz hcz using hex
  have hz0 : ∀ k : ℕ, z (k + 1) ≠ 0 := fun k h0 => by
    have h1 := hz (k + 1)
    rw [h0] at h1
    have h2 : ‖toPlane (0 : ℤ × ℤ)‖ = 0 := by simp [toPlane]
    rw [h2] at h1
    have h3 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  -- a subsequence converging in direction to a unit vector `u`
  obtain ⟨u, φ, hu1, hφ, hlim⟩ := UniformAvoidanceAux.exists_subseq_tendsto_unitDir hz0
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  -- `f = Dμ(u)` is a supporting form with `u` in its contact arc
  obtain ⟨μ, hμ⟩ := Shape.exists_isShapeNorm P hP
  have hd : DifferentiableAt ℝ μ.1 u :=
    Main.differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ u hu0
  have hsupp := Convex.isSupportAt_fderiv μ.2 hu0 hd
  have hf : IsSupporting μ (fderiv ℝ μ.1 u) := hsupp.isSupporting μ.2 hu0
  have huC : u ∈ contactArc μ (fderiv ℝ μ.1 u) := Convex.mem_contactArc_of_isSupportAt hu1 hsupp
  -- the terminals along the subsequence tend to the contact arc
  have hnat : Tendsto (fun k => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hesc : Tendsto (fun k => ‖toPlane (z (φ k + 1))‖) atTop atTop :=
    tendsto_atTop_mono (fun k => hz (φ k + 1)) hnat
  have hwC : Tendsto (fun k => z (φ k + 1)) atTop (toContact (contactArc μ (fderiv ℝ μ.1 u))) :=
    UniformAvoidanceAux.tendsto_toContact_of_tendsto_unitDir huC hesc hlim
  -- almost surely the origin is eventually not on any geodesic from a far start (square avoidance, `S = {0}`)
  have hae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ {ω : Config | ∃ b : ℤ × ℤ, ((φ k + 1 : ℕ) : ℝ) ≤ ‖toPlane b‖ ∧
      passExcess ω 0 b (z (φ k + 1)) ≤ 0} := by
    filter_upwards [ae_eventually_notMem_support P hP μ hμ _ hf,
      ae_forall_pos_and_existsUnique_isGeodesic P hP] with ω hav hgeo
    have hgex : ∀ u v : ℤ × ℤ, ∃ p : grid.Walk u v, IsGeodesic ω p := fun u v => (hgeo.2 u v).exists
    obtain ⟨pa, hpa, pb, hpb, hmain⟩ := Filter.eventually_prod_iff.1 (hav {0})
    obtain ⟨C, hC⟩ := ((Filter.eventually_cofinite.1 hpa).image (fun b : ℤ × ℤ => ‖toPlane b‖)).bddAbove
    filter_upwards [hwC.eventually hpb, hnat.eventually_gt_atTop C] with k hk hkC
    rintro ⟨b, hb, hexc⟩
    have hpab : pa b := by
      by_contra hn
      have h1 : ‖toPlane b‖ ≤ C := hC ⟨b, hn, rfl⟩
      linarith
    obtain ⟨p, hp, h0⟩ := UniformAvoidanceAux.exists_isGeodesic_zero_mem_support hgex hexc
    exact hmain hpab hk p hp 0 (Finset.mem_singleton_self 0) h0
  -- bounded convergence contradicts the lower bound `c`
  have hlimP := UniformAvoidanceAux.tendsto_measure_zero_of_ae_eventually_notMem (P := P)
    (fun k => UniformAvoidanceAux.measurableSet_passEvent _ _) hae
  have hc : c ≤ 0 := ge_of_tendsto' hlimP fun k => (hcz (φ k + 1)).le
  exact absurd (hc0.trans_le hc) (lt_irrefl 0)

end AhlbergHoffman.Ordinary
