/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyConfinedShift

/-!
# The late-witness lemma with sector confinement

The conclusion of `ae_late_witnesses_of_planar`, with
the witness rays confined to the closed sector region of the two references at the root.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem ae_late_witnesses_confined_of_planar (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {q qU : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU)
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    (hCcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ C (latticeShift z ω) ↔ (fun k => g k + z) ∈ C ω)
    (hPcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔ (fun k => g k + z) ∈ Pr ω)
    (hCtail : ∀ᵐ ω ∂P, ∀ g ∈ C ω, ∀ i, (fun k => g (i + k)) ∈ C ω)
    (hCsect : ∀ᵐ ω ∂P, ∀ g ∈ C ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hPtail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ Pr ω ↔ g' ∈ Pr ω))
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω})
    (hA17 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hlower : ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → (A (toPlane v)) 1 ≤ -10 →
      (∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = L k ∧ ∀ j, i ≤ j → InSector L U (g j))
    (hupper : ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → 10 ≤ (A (toPlane v)) 1 →
      (∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = U k ∧ ∀ j, i ≤ j → InSector L U (g j)) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧ ∀ i, InSector (FL ω x) (FU ω x) (g i)) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧ ∀ i, InSector (FL ω x) (FU ω x) (g i) := by
  have hz := ae_late_zero_of_planar P hP hqU hL hU C Pr hCm hPm hCcov hPcov hCtail hCsect hPtail
    hpos hA17 hA21 hlower hupper
  have hall : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, LateZero (latticeShift x ω) FL FU C Pr := by
    rw [ae_all_iff]
    intro x
    exact (hP.ergodic.1 x).quasiMeasurePreserving.ae hz
  filter_upwards [hall, hL.1.2.2.1, hU.1.2.2.1, hCcov, hPcov] with ω h cl cu cc cp x R M
  exact lateZero_transfer x (h x) (by rw [cl 0 x, zero_add]) (by rw [cu 0 x, zero_add])
    (fun g => cc x g) (fun g => cp x g) R M

end AhlbergHoffman.A2.PartB.Late
