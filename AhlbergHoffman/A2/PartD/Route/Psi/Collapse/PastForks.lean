/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S21S22
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder

/-!
# The flow label past the forks

For a ray `g` of `𝒪_J(u)` and `n` with `g[0, n]` off the prefixes of the three forks, the cylinder
`Cyl_u(g[0, n])` lies in `𝒪_J(u)` (by the statement on cylinders inside a strict interval of ends), so its
maximum is `n`-good in `𝒪_J(u)` with the same `n`-th edge as
`g`, and the first assertion of clause (a) applies to it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

theorem ae_flowLabel_past_forks_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays p.1 u →
      EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n : ℕ, pathPrefix g n ≠ pathPrefix (Gm p.1 u) n →
        pathPrefix g n ≠ pathPrefix (Ga p.1 u) n → pathPrefix g n ≠ pathPrefix (Gb p.1 u) n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p := by
  obtain ⟨gmax, -, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  obtain ⟨hfst, -⟩ := flowLimit_stationary_marginal_proof P hP hGm M hM hΩs L νs hνs ν hν
  have hP' : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ (∀ x, Ga ω x ∈ rays ω x) ∧ (∀ x, Gb ω x ∈ rays ω x) ∧
      (∀ x, Gm ω x ∈ rays ω x) ∧ (∀ x : ℤ × ℤ, EndsCCW (Gm ω x) (Ga ω x) (Gb ω x)) ∧
      ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        Q ≠ pathPrefix (Gm ω v) Q.length →
        gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω) := by
    filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1,
      ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm, hgmax] with ω h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hlift := ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact hP')
  filter_upwards [hlift, hΨ] with p hp hag
  obtain ⟨hω, hAr, hBr, hMr, hord, hgmp⟩ := hp
  intro u g hg hJ n hm ha hb e he
  have hn : 1 ≤ n := by
    by_contra hn
    have : n = 0 := by omega
    exact hm (by simp [this, pathPrefix])
  have hne_Q : pathPrefix g n ≠ pathPrefix (Gm p.1 u) (pathPrefix g n).length := by
    rw [length_pathPrefix]; exact hm
  obtain ⟨m1, m2⟩ := hgmp u (pathPrefix g n) ⟨g, mem_cyl_pathPrefix hg n⟩ hne_Q
  have hconv : ∀ {g₁ g₂ g₃ : ℕ → ℤ × ℤ}, g₁ ∈ cyl p.1 u (pathPrefix g n) →
      g₂ ∈ cyl p.1 u (pathPrefix g n) → g₃ ∈ rays p.1 u → EndsLE (Gm p.1 u) g₁ g₃ →
        EndsLE (Gm p.1 u) g₃ g₂ → g₃ ∈ cyl p.1 u (pathPrefix g n) :=
    fun {g₁ g₂ g₃} h1 h2 h3 l1 l2 => mem_cyl_of_endsLE_proof hω (hMr u) hne_Q h1 h2 h3 l1 l2
  have hJ' := endsCCW_gap_of_mem_cyl hω (hMr u) (hAr u) (hBr u) (hord u) hg hJ ha hb hconv m1
  have hgood0 := isGoodRay_of_isMax hne_Q m1 m2
  rw [length_pathPrefix] at hgood0
  have hpre : pathPrefix (gmax u (pathPrefix g n) p.1) n = pathPrefix g n := by
    have := codedRays_pathPrefix_of_mem_cyl m1
    rwa [length_pathPrefix] at this
  have hk1 : g (n - 1) = (gmax u (pathPrefix g n) p.1) (n - 1) ∧
      g n = (gmax u (pathPrefix g n) p.1) n := by
    have h0 : g 0 = u := hg.1
    have h0' : (gmax u (pathPrefix g n) p.1) 0 = u := m1.1.1
    have hc : ∀ i, 1 ≤ i → i ≤ n → g i = (gmax u (pathPrefix g n) p.1) i := by
      intro i hi hin
      have := List.getElem_of_eq hpre (show i - 1 < (pathPrefix (gmax u (pathPrefix g n) p.1) n).length by
        rw [length_pathPrefix]; omega)
      simp only [getElem_pathPrefix, Nat.sub_add_cancel hi] at this
      exact this.symm
    refine ⟨?_, hc n hn le_rfl⟩
    rcases Nat.eq_zero_or_pos (n - 1) with h | h
    · rw [h, h0, h0']
    · exact hc _ h (by omega)
  exact hag u n _ hgood0 hJ' n le_rfl e (by rw [he, hk1.1, hk1.2])

end AhlbergHoffman.A2.PartD
