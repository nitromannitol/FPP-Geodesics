/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Assembly
public import AhlbergHoffman.A2.PartB.IdealAux.BracketLimit

/-!
# The bracketing premise of the conditional ideal-cut assembly

Almost sure form of the pathwise bracketing step: the premise `hbrk` of the assembly.
Premises beyond the assembly's own: the references coalesce
(from the canonical families), the ideal binders `htail`, `hup`, `hL𝒰` of the ideal cut, the four
clauses of the rooted infimum (which the assembly extracts from `hsel`), compatibility,
and confined late witnesses for the class of `G`-rays (premise `hwit`). The planar
bracketing step is proved by the geodesic trap.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Ideal

theorem ae_bracket (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {FL FU FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (𝒰 Pr : Config → Set (ℕ → ℤ × ℤ)) (β : Bool)
    (hrefs : ∀ᵐ ω ∂P, ∀ x, FL ω x ∈ rays ω x ∧ FU ω x ∈ rays ω x ∧ FE ω x ∈ rays ω x)
    (hext : ∀ᵐ ω ∂P, ∀ x, EndsCCW (FU ω x) (FE ω x) (FL ω x))
    (hLc : ∀ᵐ ω ∂P, ∀ x y, Coalesce (FL ω x) (FL ω y))
    (hUc : ∀ᵐ ω ∂P, ∀ x y, Coalesce (FU ω x) (FU ω y))
    (hEc : ∀ᵐ ω ∂P, ∀ x y, Coalesce (FE ω x) (FE ω y))
    (htail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
      Coalesce g g' → (g ∈ 𝒰 ω ↔ g' ∈ 𝒰 ω))
    (hsub : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hup : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) →
      EndsIcc (FL ω (h 0)) (FU ω (h 0)) h → EndsCCW (FE ω (g 0)) g h → h ∈ 𝒰 ω)
    (hL𝒰 : ∀ᵐ ω ∂P, ∀ x, FL ω x ∉ 𝒰 ω) (hU𝒰 : ∀ᵐ ω ∂P, ∀ x, FU ω x ∈ 𝒰 ω)
    (hG : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
      (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
      ∀ g ∈ 𝒰 ω, g ∈ rays ω x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g)
    (hβ : ∀ᵐ ω ∂P, ∀ x, (G ω x ∈ 𝒰 ω ↔ β = true))
    (hcompat : ∀ᵐ ω ∂P, ∀ x i n, G ω (G ω x i) n = G ω x (i + n))
    (hwit : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ Pr ω ∧ g 0 = FL ω x k ∧
        EndsIcc (FL ω x) (FU ω x) g ∧ (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
      ∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ Pr ω ∧ g 0 = FU ω x k ∧
        EndsIcc (FL ω x) (FU ω x) g ∧ (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) :
    ∀ᵐ ω ∂P, ∀ x y, FavorableRel β FE G ω x y →
      ∀ k, IsGeodesicPrefixLimit ω x (G ω y) k → k = G ω x := by
  filter_upwards [ae_isMetricConfig P hP, hrefs, hext, hLc, hUc, hEc, htail, hsub, hup, hL𝒰,
    hU𝒰, hG, hβ, hcompat, hwit] with ω hω h1 h2 h3 h4 h5 h6 h7 h8 h9 h9' h10 h11 h12 h13
  have env : CompatEnv ω (𝒰 ω) (FL ω) (FU ω) (FE ω) (G ω) :=
    ⟨hω, h1, h2, h3, h4, h5, h6, h8, h7, h9, fun y =>
      ⟨(h10 y).1, (h10 y).2.1, (h10 y).2.2.1, (h10 y).2.2.2⟩⟩
  intro x y hF k hk
  exact limit_eq_of_favorable env h9' h11 h12 h13 hF hk

end AhlbergHoffman.A2.PartB.Ideal
