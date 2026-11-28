/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Main
public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Order
public import AhlbergHoffman.A2.PartD.Route.DefectBasics
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

/-!
# The event `Σ_good`
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

private theorem stabGood_eq_gmax {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ} {ω : Config} (hmet : IsMetricConfig ω)
    (hmax : ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    {u : ℤ × ℤ} {k : ℕ} {g : ℕ → ℤ × ℤ} (hg : IsGoodRay (Gm ω u) ω u k g) :
    (pathPrefix g k).length = k ∧ (cyl ω u (pathPrefix g k)).Nonempty ∧
      pathPrefix g k ≠ pathPrefix (Gm ω u) (pathPrefix g k).length ∧
      gmax u (pathPrefix g k) ω = g := by
  have hlen : (pathPrefix g k).length = k := by simp [pathPrefix]
  have hcyl : g ∈ cyl ω u (pathPrefix g k) := by
    refine ⟨hg.1, fun i hi => ?_⟩
    simp [pathPrefix]
  have hne : pathPrefix g k ≠ pathPrefix (Gm ω u) (pathPrefix g k).length := by
    rw [hlen]; exact hg.2.1
  obtain ⟨hmem, hle⟩ := hmax u _ ⟨g, hcyl⟩ hne
  have h1 : EndsLE (Gm ω u) g (gmax u (pathPrefix g k) ω) := hle g hcyl
  have h2 : EndsLE (Gm ω u) (gmax u (pathPrefix g k) ω) g := hg.2.2 _ hmem
  have hc := coalesce_of_endsLE_of_endsLE h1 h2
  exact ⟨hlen, ⟨g, hcyl⟩, hne, (eq_of_coalesce_rays_proof hmet hmem.1 hg.1
    (PartA.coalesce_symmetric hc))⟩

/-- **The event `Σ_good`.** -/
theorem ae_flowLimit_stabGood_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), StabGood Gm p := by
  obtain ⟨hprob, hmarg0, -, -⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  have hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P := fun m => by
    rw [(hνs m).choose_spec]; exact hmarg0 _
  obtain ⟨G, hGmeas, hG0, hGgood⟩ := step1_exists_good P hP hGm hΩs gmax hgmax
  have hGae := step1_ae_fst_mem P ν hν hmarg hGmeas hG0
  have h95 := ae_flowLimit_stabilization_proof P hP hGm gmax hgm hgmax M hM hΩs L νs hνs ν hν
  have h96 := ae_flowLimit_order_proof P hP hGm gmax hgm hgmax M hM hΩs L hL νs hνs ν hν
  filter_upwards [hGae, h95, h96] with p hpG hp95 hp96
  obtain ⟨⟨hmet, -, -, hmax⟩, -⟩ := hGgood p.1 hpG
  refine ⟨fun u k g hk hg n hn => ?_, fun u v k k' g g' hk hk' hg hg' hle => ?_⟩
  · obtain ⟨hlen, hne, hpre, heq⟩ := stabGood_eq_gmax hmet hmax hg
    have := hp95 u (pathPrefix g k) n (by rw [hlen]; exact hk) (by rw [hlen]; exact hn) hne hpre
    rw [heq, hlen] at this
    exact this
  · obtain ⟨hlen, hne, hpre, heq⟩ := stabGood_eq_gmax hmet hmax hg
    obtain ⟨hlen', hne', hpre', heq'⟩ := stabGood_eq_gmax hmet hmax hg'
    have := hp96 u v (pathPrefix g k) (pathPrefix g' k') (by rw [hlen]; exact hk)
      (by rw [hlen']; exact hk') hne hne' hpre hpre' (by rw [heq, heq']; exact hle)
    rw [heq, heq', hlen, hlen'] at this
    exact this

end AhlbergHoffman.A2.PartD
