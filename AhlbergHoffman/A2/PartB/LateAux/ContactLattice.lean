/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeLower
public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeUpper
public import AhlbergHoffman.A2.PartB.LateAux.ContactRays

/-!
# The lattice contact lemmas for the late-witness lemma

The lower and upper contact lemmas with sector confinement, in the lattice band form taken by the
late-witness assemblies (`Late.ae_late_witnesses_of_planar`,
`Late.ae_late_witnesses_confined_of_planar`): the conditional forms
`exists_contact_lower_lattice_of_turned_ray`, `exists_contact_upper_lattice_of_turned_ray` applied to
the turned ray `exists_turned_ray`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

/-- The lower lattice contact lemma with sector confinement after the last contact. -/
theorem exists_contact_lower_lattice {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} (hL : L ∈ rays ω 0) (hU : U ∈ rays ω 0)
    (hLU : ¬ Coalesce L U) {v : ℤ × ℤ} (hg : g ∈ rays ω v)
    (hsect : EndsIcc L U g) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hrot : dir U = planeRot '' dir L)
    (hv : (A (toPlane v)) 1 ≤ -10)
    (hΓ : ∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
      3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|)
    (hP : ∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) :
    ∃ i k, g i = L k ∧ ∀ j, i ≤ j → InSector L U (g j) :=
  exists_contact_lower_lattice_of_turned_ray exists_turned_ray
    hω hL hU hLU hg hsect A hdet hLd hUd hrot hv hΓ hP

/-- The upper lattice contact lemma with sector confinement after the last contact. -/
theorem exists_contact_upper_lattice {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} (hL : L ∈ rays ω 0) (hU : U ∈ rays ω 0)
    (hLU : ¬ Coalesce L U) {v : ℤ × ℤ} (hg : g ∈ rays ω v)
    (hsect : EndsIcc L U g) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hrot : dir U = planeRot '' dir L)
    (hv : 10 ≤ (A (toPlane v)) 1)
    (hΓ : ∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
      3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|)
    (hP : ∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) :
    ∃ i k, g i = U k ∧ ∀ j, i ≤ j → InSector L U (g j) :=
  exists_contact_upper_lattice_of_turned_ray exists_turned_ray
    hω hL hU hLU hg hsect A hdet hLd hUd hrot hv hΓ hP

end AhlbergHoffman.A2.PartB.Late
