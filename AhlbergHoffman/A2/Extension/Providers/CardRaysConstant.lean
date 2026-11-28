/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Continuum
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartA
public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.PartD

/-!
# Proof of `AhlbergHoffman.A2.exists_card_rays_eq`

Theorem 2.4 of Ahlberg and Hoffman under A2. Case 1: if `D` is uncountable, every root has
`2^ℵ₀` rays. If `D` is countable, either almost surely every `𝒪_J` is empty (Case 2), and then
`κ = |D|`, a positive multiple of four (by the free `ℤ/4` action) or `ℵ₀`; or almost surely every
root has infinitely many rays (Case 3), and then a zero–one law, a transfer between roots and the
Cantor–Bendixson dichotomy give `ℵ₀` or `2^ℵ₀` at every root. The clauses for an arbitrary choice
of canonical families follow from the uniqueness of an almost sure cardinal and the same
dichotomy.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Extension.Providers.CardRaysConstant

/-- **One deterministic number of rays** (Theorem 2.4 of Ahlberg and Hoffman under A2). Under
A2 there is a deterministic cardinal `κ`, a positive multiple of `4`, `ℵ₀` or `2^{ℵ₀}`, such that
almost surely every root has exactly `κ` rays. Moreover `κ = 2^{ℵ₀}` if `D` is uncountable; and if
`D` is countable, then `κ = |D|` when almost surely every complementary end interval `𝒪_J` is
empty, and `κ ∈ {ℵ₀, 2^{ℵ₀}}` otherwise. -/
theorem exists_card_rays_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ κ : Cardinal,
      ((∃ m : ℕ, 1 ≤ m ∧ κ = ((4 * m : ℕ) : Cardinal)) ∨ κ = Cardinal.aleph0 ∨
          κ = Cardinal.continuum) ∧
        (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ) ∧
        (¬ (slopeSet P).Countable → κ = Cardinal.continuum) ∧
        ((slopeSet P).Countable →
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
              IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
            ((∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.mk (slopeSet P)) ∧
            (¬ (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum)) :=
  by
  classical
  -- an almost sure cardinal is unique
  have huniq : ∀ κ κ' : Cardinal, (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ) →
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ') → κ = κ' := by
    intro κ κ' h h'
    obtain ⟨ω, h1, h2⟩ := (h.and h').exists
    exact (h1 0).symm.trans (h2 0)
  by_cases hD : (slopeSet P).Countable
  · -- `D` countable: Cases 2 and 3
    obtain ⟨-, G0, -, hG0⟩ := PartA.exists_labelSkeleton_canonical P hP
    have hG0g : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        IsCanonicalFamily P (G0 a) a ∧ IsCanonicalFamily P (G0 b) b :=
      fun a b hab => ⟨hG0 a hab.1, hG0 b hab.2.1⟩
    obtain ⟨κ, hκr, hκ⟩ : ∃ κ : Cardinal,
        ((∃ m : ℕ, 1 ≤ m ∧ κ = ((4 * m : ℕ) : Cardinal)) ∨ κ = Cardinal.aleph0 ∨
          κ = Cardinal.continuum) ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ := by
      rcases PartD.ae_gaps_empty_or_aleph0_le_card_rays P hP G0 hG0g with hE | hinf
      · -- Case 2: `κ = |D|`, a positive multiple of four or `ℵ₀`
        refine ⟨Cardinal.mk (slopeSet P), ?_, PartA.ae_card_rays_of_countable P hP hD G0 hG0g hE⟩
        by_cases hfin : (slopeSet P).Finite
        · exact Or.inl (PartD.card_slopeSet_of_finite P hP hfin)
        · have := hD.to_subtype
          have : Infinite (slopeSet P) := Set.infinite_coe_iff.2 hfin
          exact Or.inr (Or.inl (Cardinal.mk_eq_aleph0 _))
      · -- Case 3: `ℵ₀` or `2^ℵ₀`, by the zero–one law and the transfer between roots
        rcases PartD.ae_card_rays_eq_continuum_or_ae_ne P hP with hc | hnc
        · refine ⟨Cardinal.continuum, Or.inr (Or.inr rfl), ?_⟩
          filter_upwards [hc, PartD.ae_card_rays_continuum_transfer P hP] with ω h0 ht x
          exact ht x 0 h0
        · refine ⟨Cardinal.aleph0, Or.inr (Or.inl rfl), ?_⟩
          filter_upwards [hnc, hinf, PartD.ae_card_rays_continuum_transfer P hP] with ω h0 hi ht x
          rcases PartD.card_rays_le_aleph0_or_eq_continuum ω x with hle | heq
          · exact le_antisymm hle (hi x)
          · exact absurd (ht 0 x heq) h0
    refine ⟨κ, hκr, hκ, fun h => absurd hD h, fun _ G hG => ⟨fun hE => ?_, fun hE => ?_⟩⟩
    · exact huniq _ _ hκ (PartA.ae_card_rays_of_countable P hP hD G hG hE)
    · rcases PartD.ae_gaps_empty_or_aleph0_le_card_rays P hP G hG with h | hinf
      · exact absurd h hE
      · have hle : Cardinal.aleph0 ≤ κ := by
          obtain ⟨ω, h1, h2⟩ := (hκ.and hinf).exists
          exact (h1 0) ▸ h2 0
        rcases hκr with ⟨m, -, rfl⟩ | h | h
        · exact absurd hle (not_le.2 Cardinal.natCast_lt_aleph0)
        · exact Or.inl h
        · exact Or.inr h
  · -- `D` uncountable: Case 1
    refine ⟨Cardinal.continuum, Or.inr (Or.inr rfl), ?_, fun _ => rfl, fun h => absurd h hD⟩
    filter_upwards [PartA.ae_card_slopeSet_le P hP] with ω h x
    exact le_antisymm (PartA.card_rays_le_continuum ω x)
      ((PartA.card_slopeSet_of_not_countable P hP hD) ▸ h x)

end AhlbergHoffman.A2.Extension.Providers.CardRaysConstant
