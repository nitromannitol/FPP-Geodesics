/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Compat

/-!
# Almost sure compatibility of the rooted infimum family

The pathwise compatibility theorem, assembled on one full event. The conclusion of the maximum
case of the one-sided root transfer (`ae_transfer_max`) enters as a premise identical to
that conclusion, and the global upper closure is the hypothesis `hup` of the ideal cut.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Ideal

theorem ae_compat (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {FL FU FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (𝒰 : Config → Set (ℕ → ℤ × ℤ))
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
    (hL𝒰 : ∀ᵐ ω ∂P, ∀ x, FL ω x ∉ 𝒰 ω)
    (hG : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
      (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
      ∀ g ∈ 𝒰 ω, g ∈ rays ω x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g)
    (hB03 : ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (FL ω v) m → ¬ AgreeUpTo h (FU ω v) m → ¬ AgreeUpTo h (FE ω v) m →
      EndsIcc (FL ω v) (FU ω v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE ω v) h' h) →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) h k) :
    ∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k) := by
  filter_upwards [ae_isMetricConfig P hP, hrefs, hext, hLc, hUc, hEc, htail, hsub, hup, hL𝒰, hG,
    hB03] with ω hω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  intro x i k
  have env : CompatEnv ω (𝒰 ω) (FL ω) (FU ω) (FE ω) (G ω) :=
    ⟨hω, h1, h2, h3, h4, h5, h6, h8, h7, h9, fun y =>
      ⟨(h10 y).1, (h10 y).2.1, (h10 y).2.2.1, (h10 y).2.2.2⟩⟩
  exact congrFun (compat_suffix_eq env h11 x i) k

end AhlbergHoffman.A2.PartB.Ideal
