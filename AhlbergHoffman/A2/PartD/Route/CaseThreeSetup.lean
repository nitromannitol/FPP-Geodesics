/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxZeroOne
public import AhlbergHoffman.A2.PartB.Obligations.GapSet

/-!
# Case 3 of the constant ray cardinality: infinitely many rays at every root

If the slope set is countable and some gap has an interior ray set that is not almost surely empty,
then almost surely every root has infinitely many rays.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

theorem ae_rays_infinite_of_not_ae_gaps_empty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : (slopeSet P).Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b)
    (hne : ¬ (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x))) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, (rays ω x).Infinite := by
  classical
  have hcnt : {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap (slopeSet P) p.1 p.2}.Countable :=
    (hD.prod hD).mono fun p hp => Set.mk_mem_prod hp.1 hp.2.1
  have : Countable {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) // IsGap (slopeSet P) p.1 p.2} :=
    hcnt.to_subtype
  have key : ∃ p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ), IsGap (slopeSet P) p.1 p.2 ∧
      ¬ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G p.1 ω x) g (G p.2 ω x) := by
    by_contra hcon
    push Not at hcon
    apply hne
    have := (ae_all_iff (μ := P) (ι := {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) //
      IsGap (slopeSet P) p.1 p.2})).2 (fun p => hcon p.1 p.2)
    filter_upwards [this] with ω h a b hab
    exact h ⟨(a, b), hab⟩
  obtain ⟨⟨a, b⟩, hab, hnot⟩ := key
  obtain ⟨hGa, hGb⟩ := hG a b hab
  have hB := PartB.ae_gap_empty_or_infinite P hP hab hGa hGb
  have hz := PartA.zero_one_gap_nonempty P hP hGa.1 hGb.1 hB
  rcases hz with h | h
  · exact absurd h hnot
  · filter_upwards [hB, h] with ω hω hne'
    intro x
    rcases hω with h1 | h1
    · obtain ⟨g, hg, he⟩ := hne' 0
      exact absurd he (h1 0 g hg)
    · exact (h1 x).mono fun g hg => hg.1
end AhlbergHoffman.A2.PartD
