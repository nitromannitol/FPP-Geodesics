/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.EndToEnd
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyConfined

/-!
# The ideal cut end to end, second form

The inputs of the confined late assembly (the common direction set of a canonical family, the end order of
canonical families, the two lattice contact lemmas) as `Prop` abbreviations, and the confined late
statement derived from them.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Ideal

open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.Late

/-- The conclusion on the common direction set of a canonical family, in the form the
late assembly takes it. -/
def LateA17 (P : Measure Config) [IsProbabilityMeasure P] : Prop :=
  ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K

/-- The lower lattice contact lemma, in the form the late assembly takes it. -/
def LowerContactStmt : Prop :=
  ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → (A (toPlane v)) 1 ≤ -10 →
      (∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = L k ∧ ∀ j, i ≤ j → InSector L U (g j)

/-- The upper lattice contact lemma, in the form the late assembly takes it. -/
def UpperContactStmt : Prop :=
  ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → 10 ≤ (A (toPlane v)) 1 →
      (∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = U k ∧ ∀ j, i ≤ j → InSector L U (g j)

theorem lateConfined_of_inputs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {q qU : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU) (hA17 : LateA17 P) (hA21 : GapSetAux.CompareStmt P)
    (hlower : LowerContactStmt) (hupper : UpperContactStmt) :
    LateConfinedStmt P FL FU := fun C Pr hCm hPm hCcov hPcov hCtail hCsect hPtail hpos =>
  ae_late_witnesses_confined_of_planar P hP hqU hL hU C Pr hCm hPm hCcov hPcov hCtail hCsect
    hPtail hpos hA17 hA21 hlower hupper

end AhlbergHoffman.A2.PartB.Ideal
