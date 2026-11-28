/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.PartB.LateAux.Assembly
public import AhlbergHoffman.A2.PartB.LateAux.ContactLattice
public import AhlbergHoffman.A2.PartB.IdealAux.EndToEnd2Main
public import AhlbergHoffman.A2.PartB.Obligations.Transfer
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Families

/-!
# Late witnesses and covariant ideal cuts

The late-witness lemma (the two direction-arc cases and the contact extraction) and the ideal cut lemma (rooted infima,
compatibility by the one-sided root transfer lemma, determinism of the ideal bit and of the direction set by the late-witness lemma, favorable
roots and a weak limit, contact sector and the contact sector lemma).

Conventions. `L < U` are consecutive quarter-turn rotations of a canonical reference: canonical families `G_L`,
`G_U` with slopes `q` and `q_U = q ∘ Rot³` (the normal of `U` is the normal of `L` turned by `+π/2`). A class of
rays is a map `C ω ⊆ (ℕ → ℤ²)` (the rays of the class at all roots), measurable as a subset of
`Config × (ℕ → ℤ²)`, translation covariant (`g ∈ C (θ_z ω) ↔ g + z ∈ C ω`), tail closed (suffixes stay in the
class) and contained in the sector `[L, U]`; a property is tail invariant when it depends only on the end
(coalescing rays have it together; the condition is on rays only). Covariance, tail closure and tail invariance are required almost
surely (classes built from canonical families have them only almost surely, as the families' covariance).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB

/-- **Late witnesses**: under A2, if a measurable covariant tail-invariant property `Pr` holds
with positive probability for some ray of a measurable covariant tail-closed class `C` of rays in `[L, U]`
from `0`, then almost surely, at every root `x` and for every box `K_R`, there are vertices arbitrarily far
along `L(x)` and along `U(x)` from which rays of `C` with `Pr` start, stay in `[L(x), U(x)]` and avoid
`K_R`. -/
theorem ae_late_witnesses (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω}) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2| := by
  exact Late.ae_late_witnesses_of_planar P hP hqU hL hU C Pr hCm hPm hCcov hPcov hCtail hCsect
    hPtail hpos (PartA.exists_common_dir P hP) (PartA.ae_endsCCW_iff_slopeCCW P hP)
    Late.exists_contact_lower_lattice Late.exists_contact_upper_lattice

/-- **The ideal cut**: under A2, let `𝒰` be a measurable covariant upper ideal of ends in
the reference sector `[L, U]` (cut at the exterior canonical end `E`) that excludes `L` and contains `U`.
Then for some `r ∈ D` and some canonical family `G` with slope `r`, almost surely at every root `x`, `G(x)`
is the infimum, in the order of rays from `x` cut at `E`, of the rays of `𝒰` from `x`. -/
theorem exists_ideal_cut (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {q qU rE : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU) (hEx : IsCanonicalFamily P FE rE) (hsect : SlopeCCW qU rE q)
    (𝒰 : Config → Set (ℕ → ℤ × ℤ))
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (hcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ 𝒰 (latticeShift z ω) ↔ (fun k => g k + z) ∈ 𝒰 ω)
    (htail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ 𝒰 ω ↔ g' ∈ 𝒰 ω))
    (hsub : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hup : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) →
      EndsIcc (FL ω (h 0)) (FU ω (h 0)) h → EndsCCW (FE ω (g 0)) g h → h ∈ 𝒰 ω)
    (hL𝒰 : ∀ᵐ ω ∂P, ∀ x, FL ω x ∉ 𝒰 ω) (hU𝒰 : ∀ᵐ ω ∂P, ∀ x, FU ω x ∈ 𝒰 ω) :
    ∃ r ∈ slopeSet P, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
        ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
          (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
            h = G ω x ∨ EndsCCW (FE ω x) h (G ω x) := by
  exact Ideal.exists_ideal_cut_of_pieces2 P hP hqU hL hU hEx hsect 𝒰 hm hcov htail hsub hup hL𝒰 hU𝒰
    (fun h₁ h₂ h₃ => PartA.ae_endsCCW_iff_slopeCCW P hP h₁ h₂ h₃)
    (ae_transfer_max P hP hqU hL hU hEx hsect)
    (PartA.exists_common_dir P hP) Late.exists_contact_lower_lattice Late.exists_contact_upper_lattice
    (PartA.exists_stationaryCocycle_slope hP) PartA.isSupporting_of_isRecovering
    (PartA.exists_slope_of_environmental P hP) (PartA.ae_coalesce_of_dir_subset_contactArc hP)

end AhlbergHoffman.A2.PartB
