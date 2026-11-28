/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux12

/-!
# Selector helpers: the selector from the earlier statements

`exists_selector_core` states the existence of the measurable selector, with the inputs from the first group of
results and the extended order lemma `ae_order_ext_of` as
explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem exists_selector_core {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (H₀ : ℕ)
    (h12 : ∀ F : Config → Set (ℕ → Fin 16), IsFClosed F →
      ∃ ξ : Config → ℕ → Fin 16, (∀ n, Measurable fun x => ξ x n) ∧
        ∀ x, (F x).Nonempty → ξ x ∈ F x)
    (h19 : ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∀ ρ ∈ D₀ ∪ (S.DJ J).all, ¬ BusemannLinearTo ω (upperArm g) ρ ∧ ¬ BusemannLinearTo ω (lowerArm g) ρ)
    (h23 : Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ J.F.e₁) (upperDual μ J.F))
    (h29 : ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc,
      BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → J.r ρp < J.r ρq →
        DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N)
    (h31 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H)
    (hext : ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc,
      ∀ ρq : Plane →L[ℝ] ℝ, IsSupporting μ ρq → (∀ d ∈ contactArc μ ρq, 0 < inner ℝ J.F.e₂ d) →
      BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq →
        (J.r ρp < J.r ρq → DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N) ∧
        (J.r ρq < J.r ρp → DisjointTails q p ∧ ∀ᶠ N in atTop, J.ArrivesLeft q p N)) :
    ∃ (sel : Config → ℤ → ℤ × ℤ) (lab : Config → Plane →L[ℝ] ℝ),
      IsSelector P S.Ω₀ J (S.DJ J) H₀ sel lab := by
  have hmeas : ∀ ρ ∈ D₀, ∀ n, Measurable fun ω => S.G ρ ω 0 n := fun ρ hρ n =>
    (hS.canonicalTree (CanonicalData.mem_Qall_of_mem_D₀ hρ)).2.2.2.1 0 n
  exact exists_selector_of_facts J (S.DJ J) H₀ h12 (fun ω => S.G J.ρl ω 0) (fun ω => S.G J.ρr ω 0)
    (hmeas _ J.ρl_mem) (hmeas _ J.ρr_mem) (ae_selFacts hP hS J h19 h23 h29 h31 hext)

end AhlbergHoffman.Bigeo.Part2
