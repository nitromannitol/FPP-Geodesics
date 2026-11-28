/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.EndToEnd
public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedBracket

/-! # The hit dichotomy using confined late witnesses -/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open Late B07

/-- Each admissible ball is hit simultaneously at all roots, or missed simultaneously at
all roots, under the confined late-witness conclusion and the rooted-infimum data of the ideal cut. -/
theorem ae_hit_dichotomy_confined (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {FL FU FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {𝒰 : Config → Set (ℕ → ℤ × ℤ)} (hB04 : LateConfinedStmt P FL FU)
    (henv : ∀ᵐ ω ∂P, CompatEnv ω (𝒰 ω) (FL ω) (FU ω) (FE ω) (G ω))
    (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hsect : ∀ᵐ ω ∂P, ∀ x, EndsIcc (FL ω x) (FU ω x) (G ω x))
    (hGcov : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ,
      G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hcompat : ∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k))
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hSetup : ∀ᵐ ω ∂P, Setup ω (FL ω) (FU ω) A)
    {i : ℕ × ℚ} (hi : confinedBallIdx A i) :
    (∀ᵐ ω ∂P, ∀ x, G ω x ∈ hitSet (ballFam i)) ∨
      (∀ᵐ ω ∂P, ∀ x, G ω x ∉ hitSet (ballFam i)) := by
  by_cases hpos : 0 < P {ω | ∃ g ∈ familyClass G ω, g 0 = 0 ∧ g ∈ hitRays (ballFam i) ω}
  · left
    have hcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ),
        g ∈ familyClass G (latticeShift z ω) ↔ (fun k => g k + z) ∈ familyClass G ω := by
      filter_upwards [hGcov] with ω h z g
      exact familyRays_covariant (fun x z => h x z) z g
    have htail : ∀ᵐ ω ∂P, ∀ g ∈ familyClass G ω, ∀ j,
        (fun k => g (j + k)) ∈ familyClass G ω := by
      filter_upwards [hcompat] with ω h g hg j
      exact familyRays_tail h hg j
    have hsec : ∀ᵐ ω ∂P, ∀ g ∈ familyClass G ω,
        g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g := by
      filter_upwards [hRay, hsect] with ω h1 h2 g hg
      exact familyRays_sector h1 h2 hg
    have hlate := hB04 (familyClass G) (hitRays (ballFam i)) (measurableSet_familyRays hG)
      (measurableSet_hitRays Metric.isOpen_ball) hcov (ae_hitRays_cov P hP (ballFam i)) htail hsec
      (by filter_upwards with ω g g' hg hg' hc using hitRays_tail (ballFam i) ω g g' hg hg' hc) hpos
    filter_upwards [hlate, hSetup, henv, hcompat] with ω hw hS env hc x
    obtain ⟨R, hR⟩ := hit_of_confined_bracket hS env hc x hi
    obtain ⟨⟨k, -, g, ⟨w, rfl⟩, hpa, h0a, hsa, hva, hca⟩,
      ⟨l, -, g', ⟨w', rfl⟩, hpb, h0b, hsb, hvb, hcb⟩⟩ := hw x R 0
    have hwa : w = FL ω x k := (env.hG w).1.1.symm.trans h0a
    have hwb : w' = FU ω x l := (env.hG w').1.1.symm.trans h0b
    subst w
    subst w'
    exact hR k l hpa.2 hpb.2 hsa hsb hca hcb hva hvb
  · right
    have hzero : P {ω | ∃ g ∈ familyClass G ω, g 0 = 0 ∧ g ∈ hitRays (ballFam i) ω} = 0 :=
      le_antisymm (not_lt.mp hpos) zero_le
    have h0 := measure_eq_zero_iff_ae_notMem.mp hzero
    have hae : ∀ᵐ ω ∂P, ∀ z, ¬ ∃ g ∈ familyClass G (latticeShift z ω), g 0 = 0 ∧
        g ∈ hitRays (ballFam i) (latticeShift z ω) := by
      rw [ae_all_iff]
      intro z
      exact (hP.ergodic.1 z).quasiMeasurePreserving.ae h0
    filter_upwards [hae, hGcov, hRay, ae_hitRays_cov P hP (ballFam i)] with ω h1 hc hr hcov z hz
    apply h1 z
    have e : (fun k => G (latticeShift z ω) 0 k + z) = G ω z := by
      funext k
      rw [hc 0 z, zero_add, sub_add_cancel]
    refine ⟨G (latticeShift z ω) 0, ⟨0, rfl⟩, ?_, ?_⟩
    · rw [hc 0 z, zero_add]
      show G ω z 0 - z = 0
      rw [(hr z).1, sub_self]
    · refine (hcov z _).mpr ?_
      rw [e]
      exact ⟨by rw [(hr z).1]; exact hr z, hz⟩

end AhlbergHoffman.A2.PartB.Ideal
