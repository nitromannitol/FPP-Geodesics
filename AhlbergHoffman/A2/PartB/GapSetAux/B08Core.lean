/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Rooted
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-!
# Inward prefix density at the lower end of a gap, from the ideal cut and the comparison lemma
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.GapSetAux

open AhlbergHoffman.Planar

/-- The statement of the covariant ideal cut, as an input proposition. -/
def IdealCutStmt (P : Measure Config) [IsProbabilityMeasure P] : Prop :=
  ∀ {q qU rE : Plane →L[ℝ] ℝ} (_ : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P FL q)
    (_ : IsCanonicalFamily P FU qU) (_ : IsCanonicalFamily P FE rE) (_ : SlopeCCW qU rE q)
    (𝒰 : Config → Set (ℕ → ℤ × ℤ))
    (_ : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (_ : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ 𝒰 (latticeShift z ω) ↔ (fun k => g k + z) ∈ 𝒰 ω)
    (_ : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ 𝒰 ω ↔ g' ∈ 𝒰 ω))
    (_ : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (_ : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) →
      EndsIcc (FL ω (h 0)) (FU ω (h 0)) h → EndsCCW (FE ω (g 0)) g h → h ∈ 𝒰 ω)
    (_ : ∀ᵐ ω ∂P, ∀ x, FL ω x ∉ 𝒰 ω) (_ : ∀ᵐ ω ∂P, ∀ x, FU ω x ∈ 𝒰 ω),
    ∃ r ∈ slopeSet P, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
        ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
          (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
            h = G ω x ∨ EndsCCW (FE ω x) h (G ω x)

/-- The statement of the comparison of the end order with the slope order, as an input. -/
def CompareStmt (P : Measure Config) [IsProbabilityMeasure P] : Prop :=
  ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ}
    (_ : IsCanonicalFamily P G₁ r₁) (_ : IsCanonicalFamily P G₂ r₂)
    (_ : IsCanonicalFamily P G₃ r₃),
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃

/-- The core of inward prefix density at the lower end `G_a` of a gap: for every root, interior rays
share arbitrarily long prefixes with `G_a(x)`. -/
theorem ae_gap_approach_left_core (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hB05 : IdealCutStmt P) (hA21 : CompareStmt P)
    (hRc : ∀ (ω : Config) (x : ℤ × ℤ), IsCompact (rays ω x))
    {a b qU rE : Plane →L[ℝ] ℝ}
    (hqU : ∀ x : Plane, qU x = a (planeRot (planeRot (planeRot x))))
    (hgap : ∀ r ∈ slopeSet P, ¬ SlopeCCW a r b)
    {Ga Gb FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hFU : IsCanonicalFamily P FU qU) (hFE : IsCanonicalFamily P FE rE)
    (hsect : SlopeCCW qU rE a)
    (hEGU : ∀ᵐ ω ∂P, ∀ x, EndsCCW (FE ω x) (Ga ω x) (FU ω x))
    (hEGB : ∀ᵐ ω ∂P, ∀ x, EndsCCW (FE ω x) (Ga ω x) (Gb ω x))
    (hBU : ∀ᵐ ω ∂P, ∀ x, Gb ω x = FU ω x ∨ EndsCCW (Ga ω x) (Gb ω x) (FU ω x)) :
    ∀ᵐ ω ∂P, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (x : ℤ × ℤ) (m : ℕ), ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧
        AgreeUpTo g (Ga ω x) m := by
  classical
  have hm := measurableSet_mem_upperRays hGa hFU hFE
  have hcov := ae_upperRays_covariant P hP hGa hFU hFE
  have htail := ae_upperRays_tail P hGa hFU hFE
  have hup := ae_upperRays_up P (FU := FU) hGa hFE
  have hsub : ∀ᵐ ω ∂P, ∀ g ∈ upperRays Ga FU FE ω,
      g ∈ rays ω (g 0) ∧ EndsIcc (Ga ω (g 0)) (FU ω (g 0)) g :=
    Filter.Eventually.of_forall fun ω g hg => ⟨hg.1, hg.2.1⟩
  have hLn : ∀ᵐ ω ∂P, ∀ x, Ga ω x ∉ upperRays Ga FU FE ω := by
    filter_upwards [hGa.1.2.1] with ω hGaR x h
    have h0 : (Ga ω x) 0 = x := (hGaR x).1
    have h2 := h.2.2
    rw [h0] at h2
    exact (AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne h2).2.1 rfl
  have hUm : ∀ᵐ ω ∂P, ∀ x, FU ω x ∈ upperRays Ga FU FE ω := by
    filter_upwards [hFU.1.2.1, hEGU] with ω hFUR hE x
    have h0 : (FU ω x) 0 = x := (hFUR x).1
    refine ⟨by rw [h0]; exact hFUR x, ?_, ?_⟩
    · rw [h0]; exact Or.inr (Or.inl ⟨0, 0, fun _ => rfl⟩)
    · rw [h0]; exact hE x
  obtain ⟨r, hr, G, hG, hcl⟩ := hB05 hqU hGa hFU hFE hsect (upperRays Ga FU FE) hm hcov htail
    hsub hup hLn hUm
  have h4 := hA21 hFE hGa hG
  have h5 := hA21 hGa hG hGb
  have hAll : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ (∀ x, Ga ω x ∈ rays ω x) ∧ (∀ x, Gb ω x ∈ rays ω x) ∧
      (∀ x, FU ω x ∈ rays ω x) ∧ (∀ x, FE ω x ∈ rays ω x) ∧ (∀ x, G ω x ∈ rays ω x) ∧
      (∀ x, EndsCCW (FE ω x) (Ga ω x) (FU ω x)) ∧ (∀ x, EndsCCW (FE ω x) (Ga ω x) (Gb ω x)) ∧
      (∀ x, Gb ω x = FU ω x ∨ EndsCCW (Ga ω x) (Gb ω x) (FU ω x)) ∧
      (∀ x, EndsCCW (FE ω x) (Ga ω x) (G ω x) ↔ SlopeCCW rE a r) ∧
      (∀ x, EndsCCW (Ga ω x) (G ω x) (Gb ω x) ↔ SlopeCCW a r b) ∧
      (∀ x, FU ω x ∈ upperRays Ga FU FE ω) ∧
      (∀ x, (∀ g ∈ upperRays Ga FU FE ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
        ∀ h ∈ rays ω x, EndsIcc (Ga ω x) (FU ω x) h →
          (∀ g ∈ upperRays Ga FU FE ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
            h = G ω x ∨ EndsCCW (FE ω x) h (G ω x)) := by
    filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hFU.1.2.1, hFE.1.2.1,
      hG.1.2.1, hEGU, hEGB, hBU, h4, h5, hUm, hcl] with ω a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  by_cases hV : ∀ᵐ ω ∂P, ¬ ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)
  · filter_upwards [hV] with ω h hex
    exact absurd hex h
  · have hfreq : ∃ᶠ ω in ae P, ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) := hV
    obtain ⟨ω0, ⟨x0, g0, hg0r, hg0⟩, hmet0, hGaR0, hGbR0, hFUR0, hFER0, hGR0, hEGU0, hEGB0,
      hBU0, h40, h50, _, hcl0⟩ := (hfreq.and_eventually hAll).exists
    have hnot : ¬ SlopeCCW rE a r := by
      intro hs
      have hEG := (h40 x0).2 hs
      have hg0root : g0 0 = x0 := hg0r.1
      obtain ⟨hicc, hLg⟩ := interior_mem_sector hmet0 (hFER0 x0) (hGaR0 x0) (hGbR0 x0)
        (hFUR0 x0) hg0r (hEGB0 x0) (hBU0 x0) hg0
      have hg0U : g0 ∈ upperRays Ga FU FE ω0 := by
        refine ⟨by rw [hg0root]; exact hg0r, by rw [hg0root]; exact hicc, by rw [hg0root]; exact hLg⟩
      have hGg := (hcl0 x0).1 g0 hg0U hg0root
      have hint := endsCCW_inner_of_infimum hmet0 (hFER0 x0) (hGaR0 x0) (hGbR0 x0) hg0r
        (hGR0 x0) hg0 hGg hEG
      exact hgap r hr ((h50 x0).1 hint)
    filter_upwards [hAll] with ω hω hex
    obtain ⟨hmet, hGaR, hGbR, hFUR, hFER, hGR, hEGUω, hEGBω, hBUω, hω4, hω5, hUmω, hclω⟩ := hω
    intro x m
    have hGL : G ω x = Ga ω x := by
      have hLG : Ga ω x ∈ rays ω x := hGaR x
      have := (hclω x).2 (Ga ω x) hLG (Or.inl ⟨0, 0, fun _ => rfl⟩) (by
        intro g hg hg0
        have h2 := hg.2.2
        rw [hg0] at h2
        exact Or.inr h2)
      rcases this with h | h
      · exact h.symm
      · exact absurd ((hω4 x).1 h) hnot
    obtain ⟨g, hgQ, hgr, hg0, hLg, hint, hag⟩ := exists_interior_agreeUpTo hmet (hRc ω x)
      (hFER x) (hGaR x) (hGbR x) (hFUR x) (hEGUω x) (hEGBω x)
      (fun g => g ∈ upperRays Ga FU FE ω)
      (fun g hg hg0 => by
        have := hg
        obtain ⟨h1, h2, h3⟩ := this
        rw [hg0] at h1 h2 h3
        exact ⟨h1, h2, h3⟩)
      (hUmω x)
      (hclω x).2 hGL m
    exact ⟨g, hgr, hint, hag⟩

end AhlbergHoffman.A2.PartB.GapSetAux
