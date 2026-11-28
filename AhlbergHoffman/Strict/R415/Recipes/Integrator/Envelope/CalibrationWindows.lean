/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.Interpolation

/-! # Calibration and interpolation bounds for complete windows

Pointwise before taking suprema.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open Roads

theorem raw_sub_potential_primitive (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R : ParametrizedWalk) (u v : ℝ) :
    P2.rawOccurrenceCost h env R u v - centeredPotential h B env R v + centeredPotential h B env R u =
      defectPrimitive B env R v - defectPrimitive B env R u := by
  simp only [P2.rawOccurrenceCost,P2.signedOccurrencePrimitive,centeredPotential,
    defectPrimitive,interpolateSequence_sub_sequence,occurrencePotential]
  ring

theorem raw_centered_window_bound (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R : ParametrizedWalk)
    (A : ℤ) (m : ℕ)
    (hB : ∀ k, B env 0 (R.1.1 (k+1)) - B env 0 (R.1.1 k) ≤
      (env ⟨s(R.1.1 k,R.1.1 (k+1)),R.2.1 k⟩ : ℝ)) {u v : ℝ}
    (hu : R.1.2 u ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ))
    (hv : R.1.2 v ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ)) :
    |P2.rawOccurrenceCost h env R u v - centeredPotential h B env R v + centeredPotential h B env R u| ≤
      ∑ k ∈ Finset.Icc A (A+m), markedDefect B env R k := by
  have hmono := monotone_defectPrimitive hB
  have hcuts (x : ℝ) (hx : R.1.2 x ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ)) :
      cutParameter R A ≤ x ∧ x ≤ cutParameter R (A+m+1 : ℤ) := by
    refine ⟨(P1.cutParameter_le_iff R A x).mpr hx.1, ?_⟩
    apply le_of_lt
    apply (P1.lt_cutParameter_iff R (A+m+1 : ℤ) x).mpr
    exact hx.2.trans_lt (by push_cast; linarith)
  have he (k : ℤ) : markedDefect B env R k =
      defectPrimitive B env R (cutParameter R (k+1 : ℤ)) -
        defectPrimitive B env R (cutParameter R k) := by
    dsimp only [markedDefect]
    simp only [Int.cast_add,Int.cast_one]
    exact intervalDefect_eq_primitive B env R (monotone_cutParameter R
      (show (k : ℝ) ≤ (k : ℝ)+1 by linarith))
  have hsum : (∑ k ∈ Finset.Icc A (A+m), markedDefect B env R k) =
      defectPrimitive B env R (cutParameter R (A+m+1 : ℤ)) -
        defectPrimitive B env R (cutParameter R A) := by
    simp_rw [he]
    exact sum_Icc_telescope (fun k : ℤ => defectPrimitive B env R (cutParameter R k)) (by omega)
  rw [raw_sub_potential_primitive,hsum]
  exact abs_sub_le_iff.mpr
    ⟨sub_le_sub (hmono (hcuts v hv).2) (hmono (hcuts u hu).1),
      sub_le_sub (hmono (hcuts u hu).2) (hmono (hcuts v hv).1)⟩

theorem corrected_window_bound (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (r : ℝ) (A : ℤ) (m : ℕ)
    (hB : ∀ k, B env 0 (R.1.1 (k+1)) - B env 0 (R.1.1 k) ≤
      (env ⟨s(R.1.1 k,R.1.1 (k+1)),R.2.1 k⟩ : ℝ)) {u v : ℝ}
    (hu : R.1.2 u ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ))
    (hv : R.1.2 v ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ)) :
    |P2.rawOccurrenceCost h env R u v - P2.interpolatedGauge h env R g v +
      P2.interpolatedGauge h env R g u| ≤
      5 * (∑ k ∈ Finset.Icc A (A+m), markedDefect B env R k) +
      6 * (∑ k ∈ Finset.Icc A (A+m+1), markedError h B env R g r k) := by
  have hraw := raw_centered_window_bound h B env R A m hB hu hv
  have heu := interpolation_error_window h B env R g r A m hB hu
  have hev := interpolation_error_window h B env R g r A m hB hv
  let a := P2.rawOccurrenceCost h env R u v - centeredPotential h B env R v + centeredPotential h B env R u
  let b := P2.interpolatedGauge h env R g u - centeredPotential h B env R u-r
  let c := P2.interpolatedGauge h env R g v - centeredPotential h B env R v-r
  have hid : P2.rawOccurrenceCost h env R u v - P2.interpolatedGauge h env R g v +
      P2.interpolatedGauge h env R g u = a+b-c := by dsimp only [a,b,c]; ring
  rw [hid]
  have ht := (abs_sub (a+b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))
  change |a| ≤ _ at hraw
  change |b| ≤ _ at heu
  change |c| ≤ _ at hev
  linarith only [ht,hraw,heu,hev]

theorem centeredPotential_eq_of_point_eq (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R S' : ParametrizedWalk)
    (u v : ℝ) (huv : walkPoint R u = walkPoint S' v) :
    centeredPotential h B env R u = centeredPotential h B env S' v := by
  have hgraph : walkPointGraph R u = walkPointGraph S' v := Subtype.ext huv
  unfold centeredPotential
  rw [← graphPotential_walkPointGraph, ← graphPotential_walkPointGraph, hgraph, huv]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
