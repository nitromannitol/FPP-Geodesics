/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Walks

/-! # Finite marked errors control every attachment occurrence

The common additive
calibration error is allowed to be random. It cancels at a switch.
All estimates hold simultaneously in the occurrence parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open Roads

/-- The centered calibration value at the physical road occurrence. -/
def centeredPotential (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R : ParametrizedWalk) (u : ℝ) : ℝ :=
  occurrencePotential B env R u - h (walkPoint R u)

def markedError (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R : ParametrizedWalk) (g : ℤ → ℝ) (r : ℝ) (k : ℤ) : ℝ :=
  |g k - centeredPotential h B env R (cutParameter R k) - r|

def markedDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R : ParametrizedWalk) (k : ℤ) : ℝ :=
  intervalDefect B env R (cutParameter R k) (cutParameter R (k+1))

theorem raw_sub_centeredPotential (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R : ParametrizedWalk)
    {u v : ℝ} (huv : u ≤ v) :
    P2.rawOccurrenceCost h env R u v - centeredPotential h B env R v +
      centeredPotential h B env R u = intervalDefect B env R u v := by
  rw [P2.rawOccurrenceCost_eq h env R huv]
  simp only [centeredPotential, intervalDefect, map_sub]
  ring

theorem abs_correctedPeriod_le (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (r : ℝ) (k : ℤ) (hD : 0 ≤ markedDefect B env R k) :
    |P2.correctedPeriod h env R g k| ≤ markedDefect B env R k +
      markedError h B env R g r k + markedError h B env R g r (k+1) := by
  have hcuts : cutParameter R k ≤ cutParameter R (k+1 : ℤ) :=
    monotone_cutParameter R (by exact_mod_cast (show k ≤ k+1 by omega))
  have he := raw_sub_centeredPotential h B env R hcuts
  simp only [Int.cast_add, Int.cast_one] at he
  have hid : P2.correctedPeriod h env R g k = markedDefect B env R k +
      (g k-centeredPotential h B env R (cutParameter R k)-r) -
      (g (k+1)-centeredPotential h B env R (cutParameter R (k+1))-r) := by
    dsimp only [P2.correctedPeriod, markedDefect] at *
    linarith only [he]
  rw [hid]
  have hsum := abs_add_le (markedDefect B env R k)
    (g k-centeredPotential h B env R (cutParameter R k)-r)
  rw [abs_of_nonneg hD] at hsum
  have ht := (abs_sub (markedDefect B env R k +
      (g k-centeredPotential h B env R (cutParameter R k)-r))
      (g (k+1)-centeredPotential h B env R (cutParameter R (k+1))-r)).trans
    (add_le_add hsum (le_refl |g (k+1)-centeredPotential h B env R (cutParameter R (k+1))-r|))
  simpa only [markedError,Int.cast_add,Int.cast_one] using ht

/-- Floor indices of levels in a bounded marked window stay in that same integer range. -/
theorem floor_mem_window {A : ℤ} {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ)) :
    ⌊t⌋ ∈ Finset.Icc A (A+m) := by
  exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ht.1,
    (Int.floor_le_floor ht.2).trans_eq (Int.floor_intCast _)⟩

/-- Finite marked discrepancies and defects control the interpolation error
at every occurrence in the entire window, including nominal pauses. -/
theorem interpolation_error_window (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (r : ℝ) (A : ℤ) (m : ℕ)
    (hB : ∀ k, B env 0 (R.1.1 (k+1)) - B env 0 (R.1.1 k) ≤
      (env ⟨s(R.1.1 k,R.1.1 (k+1)),R.2.1 k⟩ : ℝ))
    {u : ℝ} (hu : R.1.2 u ∈ Icc (A : ℝ) ((A + (m : ℤ) : ℤ) : ℝ)) :
    |P2.interpolatedGauge h env R g u - centeredPotential h B env R u - r| ≤
      2 * (∑ k ∈ Finset.Icc A (A+m), markedDefect B env R k) +
      3 * (∑ k ∈ Finset.Icc A (A+m+1), markedError h B env R g r k) := by
  let i : ℤ := ⌊R.1.2 u⌋
  have hi := floor_mem_window hu
  change i ∈ Finset.Icc A (A+m) at hi
  have hcuts : cutParameter R i ≤ u ∧ u ≤ cutParameter R (i+1) := by
    exact ⟨(P1.cutParameter_le_iff R i u).mpr (Int.floor_le _),
      ((P1.lt_cutParameter_iff R (i+1) u).mpr (by
        simpa only [Int.cast_add,Int.cast_one] using Int.lt_floor_add_one (R.1.2 u))).le⟩
  have hD : 0 ≤ markedDefect B env R i :=
    intervalDefect_nonneg hB (monotone_cutParameter R
      (by exact_mod_cast (show i ≤ i+1 by omega)))
  have he := P2.abs_interpolation_error_le h env R g (centeredPotential h B env R) i u
    ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩ (D := markedDefect B env R i)
    (by rw [raw_sub_centeredPotential h B env R hcuts.1]; exact intervalDefect_nonneg hB hcuts.1)
    (by rw [raw_sub_centeredPotential h B env R hcuts.1];
        exact intervalDefect_mono hB le_rfl hcuts.1 hcuts.2)
  have hc := abs_correctedPeriod_le h B env R g r i hD
  have hmD (k : ℤ) : 0 ≤ markedDefect B env R k :=
    intervalDefect_nonneg hB (monotone_cutParameter R (by exact_mod_cast (show k ≤ k+1 by omega)))
  have hdi : markedDefect B env R i ≤ ∑ k ∈ Finset.Icc A (A+m), markedDefect B env R k :=
    Finset.single_le_sum (fun k _ => hmD k) hi
  have hie : i ∈ Finset.Icc A (A+m+1) := by
    have := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨this.1,by omega⟩
  have hie' : i+1 ∈ Finset.Icc A (A+m+1) := by
    have := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hei : markedError h B env R g r i ≤ ∑ k ∈ Finset.Icc A (A+m+1), markedError h B env R g r k :=
    Finset.single_le_sum (fun k _ => abs_nonneg _) hie
  have hei' : markedError h B env R g r (i+1) ≤ ∑ k ∈ Finset.Icc A (A+m+1), markedError h B env R g r k :=
    Finset.single_le_sum (fun k _ => abs_nonneg _) hie'
  have htri := abs_add_le
    ((P2.interpolatedGauge h env R g u-centeredPotential h B env R u) -
      (g i-centeredPotential h B env R (cutParameter R i)))
    (g i-centeredPotential h B env R (cutParameter R i)-r)
  have hid : (P2.interpolatedGauge h env R g u-centeredPotential h B env R u) -
      (g i-centeredPotential h B env R (cutParameter R i)) +
      (g i-centeredPotential h B env R (cutParameter R i)-r) =
      P2.interpolatedGauge h env R g u-centeredPotential h B env R u-r := by ring
  rw [hid] at htri
  change |P2.interpolatedGauge h env R g u-centeredPotential h B env R u-r| ≤ _
  change |P2.interpolatedGauge h env R g u-centeredPotential h B env R u-r| ≤
    _ + markedError h B env R g r i at htri
  linarith only [htri,he,hc,hdi,hei,hei']

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
