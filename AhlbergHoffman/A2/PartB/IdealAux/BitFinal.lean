/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BitConfined
public import AhlbergHoffman.A2.PartB.IdealAux.Measurability

/-!
# The deterministic ideal bit from confined late witnesses

Lower witnesses in the ideal force membership at the comparison root; upper
witnesses outside it force nonmembership. If either bit has positive probability
at the origin, the corresponding confined-witness conclusion therefore forces
that bit simultaneously at every root on one full event.

The two witness premises are the entire conclusion of the confined version of
the late-witness lemma, specialized to the selected-ray class and respectively the ideal and its
complement, conditional on the exact origin-positivity hypothesis. This module takes them as hypotheses.
The class hypotheses needed to obtain those premises are supplied by
`IdealAux.Measurability` from measurability, covariance, compatibility, and
rooted sector membership of the family.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Ideal

/-- A sufficiently remote confined lower witness in the ideal forces the
selected ray at the comparison root into the ideal. -/
theorem mem_of_lower_confined_witness {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ) :
    ∃ R : ℕ, ∀ k : ℕ, G (FL x k) ∈ 𝒰 →
      (∀ i, Late.InSector (FL x) (FU x) (G (FL x k) i)) →
      (∀ i, (R : ℤ) < max |(G (FL x k) i).1| |(G (FL x k) i).2|) → G x ∈ 𝒰 := by
  obtain ⟨R, hR⟩ := late_lower_order_confined env hcompat x
  refine ⟨R, fun k hg hconf hav => ?_⟩
  rcases hR k hconf hav with hc | ho
  · exact (env.tail _ _
      (by rw [(env.hG _).1.1]; exact (env.hG _).1)
      (by rw [(env.hG x).1.1]; exact (env.hG x).1) hc).mp hg
  · apply env.up _ hg _
      (by rw [(env.hG x).1.1]; exact (env.hG x).1)
      (by rw [(env.hG x).1.1]; exact (env.hG x).2.1)
    rw [(env.hG _).1.1]
    exact (PartA.endsCCW_congr_coalesce_aux (env.Ec x (FL x k))).mp ho

/-- The upper dual: a sufficiently remote confined upper witness outside
the ideal forces the selected ray at the comparison root outside it. -/
theorem not_mem_of_upper_confined_witness {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (env : CompatEnv ω 𝒰 FL FU FE G)
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k)) (x : ℤ × ℤ) :
    ∃ R : ℕ, ∀ k : ℕ, G (FU x k) ∉ 𝒰 →
      (∀ i, Late.InSector (FL x) (FU x) (G (FU x k) i)) →
      (∀ i, (R : ℤ) < max |(G (FU x k) i).1| |(G (FU x k) i).2|) → G x ∉ 𝒰 := by
  obtain ⟨R, hR⟩ := late_upper_order_confined env hcompat x
  refine ⟨R, fun k hg hconf hav hx => ?_⟩
  apply hg
  rcases hR k hconf hav with hc | ho
  · exact (env.tail _ _
      (by rw [(env.hG x).1.1]; exact (env.hG x).1)
      (by rw [(env.hG _).1.1]; exact (env.hG _).1) hc).mp hx
  · exact env.up _ hx _
      (by rw [(env.hG _).1.1]; exact (env.hG _).1)
      (by rw [(env.hG _).1.1]; exact (env.hG _).2.1)
      (by rw [(env.hG x).1.1]; exact ho)

/-- The ideal bit is deterministic and constant simultaneously at all
roots, conditional only on the two specialized confined-witness
implications. Their positivity antecedents are those of the late-witness lemma itself. -/
theorem exists_bit_of_confined_late_witnesses (P : Measure Config) [IsProbabilityMeasure P]
    {FL FU FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (𝒰 : Config → Set (ℕ → ℤ × ℤ))
    (henv : ∀ᵐ ω ∂P, CompatEnv ω (𝒰 ω) (FL ω) (FU ω) (FE ω) (G ω))
    (hcompat : ∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k))
    (hB04U : (0 < P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ 𝒰 ω}) →
      ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
        (∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ 𝒰 ω ∧ g 0 = FL ω x k ∧
          EndsIcc (FL ω x) (FU ω x) g ∧
          (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
          ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
        ∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ 𝒰 ω ∧ g 0 = FU ω x k ∧
          EndsIcc (FL ω x) (FU ω x) g ∧
          (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
          ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|)
    (hB04c : (0 < P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ (𝒰 ω)ᶜ}) →
      ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
        (∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ (𝒰 ω)ᶜ ∧ g 0 = FL ω x k ∧
          EndsIcc (FL ω x) (FU ω x) g ∧
          (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
          ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
        ∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ (𝒰 ω)ᶜ ∧ g 0 = FU ω x k ∧
          EndsIcc (FL ω x) (FU ω x) g ∧
          (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
          ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) :
    ∃ β : Bool, ∀ᵐ ω ∂P, ∀ x, (G ω x ∈ 𝒰 ω ↔ β = true) := by
  classical
  by_cases hpos : 0 < P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ 𝒰 ω}
  · refine ⟨true, ?_⟩
    filter_upwards [henv, hcompat, hB04U hpos] with ω env hc hw x
    obtain ⟨R, hR⟩ := mem_of_lower_confined_witness env hc x
    obtain ⟨k, -, g, ⟨w, rfl⟩, hg, hroot, -, hconf, hav⟩ := (hw x R 0).1
    have hwroot : w = FL ω x k := (env.hG w).1.1.symm.trans hroot
    subst w
    exact iff_of_true (hR k hg hconf hav) rfl
  · have hposc : 0 < P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ (𝒰 ω)ᶜ} := by
      by_contra hn
      have hz : P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ 𝒰 ω} = 0 :=
        le_antisymm (not_lt.mp hpos) bot_le
      have hzc : P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ (𝒰 ω)ᶜ} = 0 :=
        le_antisymm (not_lt.mp hn) bot_le
      obtain ⟨ω, env, hnu, hnc⟩ := (henv.and
        ((measure_eq_zero_iff_ae_notMem.mp hz).and
          (measure_eq_zero_iff_ae_notMem.mp hzc))).exists
      have hroot : ∀ y, G ω y 0 = y := fun y => (env.hG y).1.1
      by_cases hm : G ω 0 ∈ 𝒰 ω
      · exact hnu ((familyRays_origin_iff hroot (𝒰 ω)).mpr hm)
      · exact hnc ((familyRays_origin_iff hroot (𝒰 ω)ᶜ).mpr hm)
    refine ⟨false, ?_⟩
    filter_upwards [henv, hcompat, hB04c hposc] with ω env hc hw x
    obtain ⟨R, hR⟩ := not_mem_of_upper_confined_witness env hc x
    obtain ⟨k, -, g, ⟨w, rfl⟩, hg, hroot, -, hconf, hav⟩ := (hw x R 0).2
    have hwroot : w = FU ω x k := (env.hG w).1.1.symm.trans hroot
    subst w
    exact iff_of_false (hR k hg hconf hav) Bool.false_ne_true

end AhlbergHoffman.A2.PartB.Ideal
