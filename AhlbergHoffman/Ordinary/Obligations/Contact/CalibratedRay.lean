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
import AhlbergHoffman.Ordinary.Obligations.Inputs.SimpleMinimizers
import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirections
import AhlbergHoffman.Ordinary.Obligations.Contact.CalibratedRayAuxPrefix
import AhlbergHoffman.Ordinary.Obligations.Contact.CalibratedRayAuxGeometry

/-!
# Calibrated rays and (8.1a)

Source: Part I, Section 8 (calibration; (8.1a): `h(p_i) ≥ h(x)` on a `P`-calibrated ray from `x`).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Calibrated rays and (8.1a)** (Part I, Section 8). Under the broader law, almost surely the following holds for
every compact set `K` of unit vectors at all of which `μ` has the same derivative `f`, every ordinary limit `P`
along `z → K`, and every site `x`: there is an injective geodesic ray `g` from `x`, every limiting direction of which
lies in the contact of `f`, calibrated by `P` (`P(x, g_i) = T(x, g_i)`), every initial segment of which is retained,
i.e. for every tail `S` of terminals `z → K` and every `i` some simple geodesic from `x` to a terminal in `S` begins
with the first `i` steps of `g`; and (8.1a): every other ordinary limit `Q` (at any contact) satisfies
`h(g_i) ≥ h(x)` for `h = (P - Q)(o, ·)`, whatever the base site `o`. -/
theorem ae_exists_calibratedRay (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (K : Set Plane) (f : Plane →L[ℝ] ℝ), IsCompact K →
      (∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) →
      ∀ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl → ∀ x : ℤ × ℤ,
        ∃ g : ℕ → ℤ × ℤ, g ∈ rays ω x ∧ Function.Injective g ∧ dir g ⊆ contactArc μ f ∧
          (∀ i, Pl x (g i) = passageTime ω x (g i)) ∧
          (∀ S ∈ toContact K, ∀ i : ℕ, ∃ z ∈ S, ∃ γ : grid.Walk x z, γ.IsPath ∧ IsGeodesic ω γ ∧
            ∀ j ≤ i, γ.getVert j = g j) ∧
          ∀ (K' : Set Plane) (Ql : ℤ × ℤ → ℤ × ℤ → ℝ), IsContactLimit ω K' Ql → ∀ (o : ℤ × ℤ) (i : ℕ),
            Pl o x - Ql o x ≤ Pl o (g i) - Ql o (g i) := by
  filter_upwards [ae_exists_isPath_isGeodesic P hP μ hμ, ae_mem_contactArc_of_passExcess P hP μ hμ] with ω hs hd
  intro K f hK hf Pl hPl x
  obtain ⟨z, hz, hΔ⟩ := id hPl
  have hzc : Tendsto z atTop cofinite := hz.mono_right inf_le_left
  -- simple geodesics to the terminals, and their prefix limit `g`
  choose p hpath hgeo using fun n => hs x (z n)
  obtain ⟨g, hgray, hginj, hfreq⟩ := CalibratedRayAux.exists_ray_frequently_agree hzc p hpath hgeo
  have hg0 : g 0 = x := hgray.1
  have hgcof : Tendsto g atTop cofinite := by
    have := hginj.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  have hcal : ∀ i, Pl x (g i) = passageTime ω x (g i) := fun i =>
    CalibratedRayAux.calibration_of_frequently_agree p hgeo hΔ hfreq i
  refine ⟨g, hgray, hginj, ?_, hcal, ?_, ?_⟩
  · -- directions: (7.5) applied to the retained prefixes
    rintro u ⟨-, hucl⟩
    choose m hmn hmagree using fun n : ℕ => (Filter.frequently_atTop.1 (hfreq (n + 1))) n
    have hmtend : Tendsto m atTop atTop := tendsto_atTop_mono hmn tendsto_id
    have hexc : ∀ n, passExcess ω (g (n + 1)) x (z (m n)) = 0 := fun n =>
      CalibratedRayAux.passExcess_eq_zero_of_getVert_eq (hgeo (m n)) (hmagree n (n + 1) le_rfl)
    have hne : ∀ n : ℕ, g (n + 1) - x ≠ 0 := fun n h =>
      Nat.succ_ne_zero n (hginj ((sub_eq_zero.1 h).trans hg0.symm))
    have hw : Tendsto (fun n : ℕ => g (n + 1) - x) atTop cofinite :=
      (Equiv.subRight x).injective.tendsto_cofinite.comp (hgcof.comp (tendsto_add_atTop_nat 1))
    refine hd K f hK hf (fun _ => x) (fun n => g (n + 1)) (fun n => z (m n))
      (Shape.tendsto_norm_toPlane_cofinite.comp hw)
      ⟨‖toPlane x‖, fun n => le_mul_of_one_le_right (norm_nonneg _)
        (CalibratedRayAux.one_le_norm_toPlane (hne n))⟩
      (tendsto_const_nhds.div_atTop (Shape.tendsto_norm_toPlane_cofinite.comp (hzc.comp hmtend)))
      (hz.comp hmtend) ?_ u (CalibratedRayAux.mapClusterPt_unitDir_sub_succ hgcof x hucl)
    refine tendsto_const_nhds.congr fun n => ?_
    rw [hexc n, zero_div]
  · -- retained prefixes
    intro S hS i
    obtain ⟨n, hn, hnS⟩ := ((hfreq i).and_eventually (hz.eventually_mem hS)).exists
    exact ⟨z n, hnS, p n, hpath n, hgeo n, hn⟩
  · -- (8.1a)
    intro K' Ql hQl o i
    have h1 := hPl.add o x (g i)
    have h2 := hQl.add o x (g i)
    have h3 := hQl.abs_le x (g i)
    have h4 := le_abs_self (Ql x (g i))
    have h5 := hcal i
    linarith

end AhlbergHoffman.Ordinary
