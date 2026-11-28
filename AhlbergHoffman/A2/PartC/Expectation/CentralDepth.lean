/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Obligations.Compactness
public import AhlbergHoffman.A2.PartC.CanonicalPrefixAux
public import AhlbergHoffman.A2.PartC.Barrier.Prefixes

/-! # One deterministic depth for the central prefix exclusions -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectation_central_prefix_depth (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (C : Fin 4 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (r : Fin 4 → Plane →L[ℝ] ℝ) (hC : ∀ i, IsCanonicalFamily P (C i) (r i))
    (E a b : Config → ℕ → ℤ × ℤ)
    (hsepM : Tendsto (fun m => P {ω | AgreeUpTo (E ω) (a ω) m}) atTop (𝓝 0))
    (hsepP : Tendsto (fun m => P {ω | AgreeUpTo (E ω) (b ω) m}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m R : ℕ, 1 ≤ m ∧
      (∀ i, P (canonicalPrefixBadEvent (C i) m R) ≤ ENNReal.ofReal ε) ∧
      P {ω | AgreeUpTo (E ω) (a ω) m} ≤ ENNReal.ofReal ε ∧
      P {ω | AgreeUpTo (E ω) (b ω) m} ≤ ENNReal.ofReal ε := by
  classical
  have hεe : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hcut (i : Fin 4) : ∃ m R : ℕ, 1 ≤ m ∧
      P (canonicalPrefixBadEvent (C i) m R) ≤ ENNReal.ofReal ε :=
    exists_canonical_prefix_exclusion P hP (hC i) hε
  choose mi Ri hmi hPi using hcut
  obtain ⟨sm, hsm⟩ := (ENNReal.tendsto_nhds_zero.mp hsepM _ hεe).exists
  obtain ⟨sp, hsp⟩ := (ENNReal.tendsto_nhds_zero.mp hsepP _ hεe).exists
  let m := max (Finset.univ.sup mi) (max sm sp)
  let R := Finset.univ.sup Ri
  have hmi_le (i : Fin 4) : mi i ≤ m :=
    (Finset.le_sup (f := mi) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hRi_le (i : Fin 4) : Ri i ≤ R := Finset.le_sup (Finset.mem_univ i)
  have hm : 1 ≤ m := (hmi 0).trans (hmi_le 0)
  have hsm_le : sm ≤ m := (le_max_left sm sp).trans (le_max_right _ _)
  have hsp_le : sp ≤ m := (le_max_right sm sp).trans (le_max_right _ _)
  have hbad (i : Fin 4) : P (canonicalPrefixBadEvent (C i) m R) ≤ ENNReal.ofReal ε :=
    (measure_mono (canonicalPrefixBadEvent_mono (C i) (hmi_le i) (hRi_le i))).trans (hPi i)
  have hsm' : P {ω | AgreeUpTo (E ω) (a ω) m} ≤ ENNReal.ofReal ε := by
    have hsub : {ω | AgreeUpTo (E ω) (a ω) m} ⊆
        {ω | AgreeUpTo (E ω) (a ω) sm} := fun _ h i hi => h i (hi.trans hsm_le)
    exact (measure_mono hsub).trans hsm
  have hsp' : P {ω | AgreeUpTo (E ω) (b ω) m} ≤ ENNReal.ofReal ε := by
    have hsub : {ω | AgreeUpTo (E ω) (b ω) m} ⊆
        {ω | AgreeUpTo (E ω) (b ω) sp} := fun _ h i hi => h i (hi.trans hsp_le)
    exact (measure_mono hsub).trans hsp
  exact ⟨m, R, hm, hbad, hsm', hsp'⟩

end AhlbergHoffman.A2.PartC
