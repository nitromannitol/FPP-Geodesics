/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.CentralCutoff
public import AhlbergHoffman.A2.PartC.Expectation.CentralProbability
public import AhlbergHoffman.A2.PartC.Barrier.CornerEvent

/-! # The one-endpoint central probability estimate

The canonical-corner loss is the probability limit supplied by the corner-wedge estimate.
The inner-barrier construction and its deterministic cutoffs give the
central wedge with a fixed small error plus a sequence tending to zero.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectation_exists_central_probability_bound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    {rm rp : Plane →L[ℝ] ℝ} {Gm Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGp : IsCanonicalFamily P Gp rp)
    (Km Kp : ℕ → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
    (hKm : ∀ n k, Measurable fun ω => Km n ω k)
    (hKp : ∀ n k, Measurable fun ω => Kp n ω k)
    (hE : ∀ k, Measurable fun ω => E ω k)
    (hgood : ∀ᵐ ω ∂P, E ω ∈ rays ω 0 ∧ EndsCCW (Gp ω 0) (E ω) (Gm ω 0) ∧
      ∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧
        EndsCCW (Gm ω 0) (Km n ω) (Kp n ω) ∧ EndsCCW (Gm ω 0) (Kp n ω) (Gp ω 0))
    (hleft : (∀ᵐ ω ∂P, Tendsto (fun n => Km n ω) atTop (𝓝 (Gm ω 0))) ∨
      ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F b ∧ GapEmpty P rm b ∧ ∀ n ω, Km n ω = F ω 0)
    (hright : (∀ᵐ ω ∂P, Tendsto (fun n => Kp n ω) atTop (𝓝 (Gp ω 0))) ∨
      ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F a ∧ GapEmpty P a rp ∧ ∀ n ω, Kp n ω = F ω 0)
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    (hcorner : Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
      ω ∉ Barrier.wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) (v k)})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      ∀ k, P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
        ω ∉ Barrier.wedgeByWalkEvent (Km n) (Kp n) (v k)} ≤ ENNReal.ofReal ε + e k := by
  obtain ⟨n, B, hB, hPB, hcover⟩ := expectation_exists_central_cutoffs P hP hA20
    hGm hGp Km Kp E hKm hKp hE hgood hleft hright u v huv hε
  let A : ℕ → Set Config := fun k => {ω | 0 ∈ geoSet ω (u k) (v k)}
  let C : ℕ → Set Config := fun k =>
    Barrier.wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) (v k)
  let D : ℕ → Set Config := fun k => Barrier.wedgeByWalkEvent (Km n) (Kp n) (v k)
  have hgm (k : ℕ) : Measurable fun ω => Gm ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGm.1.1)
  have hgp (k : ℕ) : Measurable fun ω => Gp ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGp.1.1)
  have hAm (k : ℕ) : MeasurableSet (A k) := Barrier.measurableSet_mem_geoSet 0 (u k) (v k)
  have hCm (k : ℕ) : MeasurableSet (C k) :=
    Barrier.measurableSet_wedgeByWalkEvent _ _ hgm hgp (v k)
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    Barrier.measurableSet_wedgeByWalkEvent (Km n) (Kp n) (hKm n) (hKp n) (v k)
  obtain ⟨e, hlim, he⟩ := expectation_central_prob_bound_of_cover P A C D B
    hAm hCm hDm hB hPB hcorner hcover
  exact ⟨n, e, hlim, he⟩

end AhlbergHoffman.A2.PartC
