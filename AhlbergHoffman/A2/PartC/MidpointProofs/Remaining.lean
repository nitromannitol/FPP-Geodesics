/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Assembly
public import AhlbergHoffman.A2.PartC.Expectation.MidpointLower
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount

/-!
# The remaining corner cases of the midpoint theorem

The expectation bound for the cases `u_* = −v_*` and the shared-face
case with `|u_k|/|v_k| → 0`: the count-lower scheme (`expectation_midpoint_count_lower`), the endpoint scheme
(`expectation_endpoint_count`) and their combination (`expectation_case_remaining_of_schemes`). The
results of other files that it uses, and the corner-wedge estimate, enter as hypotheses with their statements.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem tendsto_midpoint_case_remaining_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hau : IsActiveCorner P μ ((μ.1 us)⁻¹ • us)) (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hcase : us = -vs ∨
      (us ≠ -vs ∧ (∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) ∧
        Tendsto (fun k => ‖toPlane (u k)‖ / ‖toPlane (v k)‖) atTop (𝓝 0)))
    (hA15 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA16 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      IsSupporting μ r)
    (hA20 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
    IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
    IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ →
    IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA29 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ p)
    (hA31 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
    ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
    Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
        ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
          (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
          ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    (hA32 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
      IsCompact (slopeSet P))
    (hA33 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    (hB06 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b → ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
    IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hA26 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (p : Plane), μ.1 p = 1 →
      (supportSet μ p).extremePoints ℝ ⊆ slopeSet P)
    (hC27 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {w : Plane}, ‖w‖ = 1 → Tendsto (fun k => unitDir (v k)) atTop (𝓝 w) →
    IsActiveCorner P μ ((μ.1 w)⁻¹ • w) → ∀ {rm rp : Plane →L[ℝ] ℝ},
    rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ →
    rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ → rm ≠ rp →
    (∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp) →
    ∀ {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, IsCanonicalFamily P Gm rm →
    IsCanonicalFamily P Gp rp → IsCanonicalFamily P Gn (-rm) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
      ¬ ∃ (hω : IsMetricConfig ω) (hm : Gm ω 0 ∈ rays ω 0) (hp : Gp ω 0 ∈ rays ω 0)
        (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp hn (Or.inr hext)}) atTop (𝓝 0))
    : Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) := by
  have hDc : IsClosed (slopeSet P) := (hA32 P hP).isClosed
  have hDs : ∀ r ∈ slopeSet P, IsSupporting μ r := fun r ⟨_, hG⟩ => hA16 P hP μ hμ hG
  have hext : ∀ {q : Plane}, μ.1 q = 1 → (supportSet μ q).extremePoints ℝ ⊆ slopeSet P :=
    fun {q} hq => hA26 P hP μ hμ q hq
  exact expectation_case_remaining_of_schemes P hP μ hμ u v huv hus hvs hu hv hav hcase
    (fun {_} hξ hξu hξv {_} hε => expectation_midpoint_count_lower P hP μ hμ
      (fun hG => hA15 P hP μ hμ hG) (fun hG hH => hA20 P hP hG hH)
      (fun h₁ h₂ h₃ => hA21 P hP h₁ h₂ h₃) (fun s r hs hmono hlim => hA31 P hP s r hs hmono hlim)
      (fun hr => hA33 P hP hr) (fun {_ _} hab {_ _} hGa hGb => hB06 P hP hab hGa hGb) hDc hDs hext hC27
      u v huv hus hvs hu hv hau hav hξ hξu hξv hε)
    (fun {_} hw hdir hlen hact {_} hε ξ ℓ M I hI => expectation_endpoint_count P hP μ hμ
      (fun hG => hA15 P hP μ hμ hG) (fun hG hH => hA20 P hP hG hH)
      (fun h₁ h₂ h₃ => hA21 P hP h₁ h₂ h₃) (fun hab => hA29 P hP μ hμ hab)
      (fun s r hs hmono hlim => hA31 P hP s r hs hmono hlim)
      (fun hr => hA33 P hP hr) (fun {_ _} hab {_ _} hGa hGb => hB06 P hP hab hGa hGb) hDc hDs hext
      u v huv hw hdir hlen hact hε ξ ℓ M I hI)

end AhlbergHoffman.A2.PartC
