/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.EndsHeavy

/-!
# The event identity for the reflected data

Proof of `Er_reflected_eq_preimage_El`. Unfolding the defining
equations of `Er` and `El`, the two membership conditions at `ω` and at `Hc ω` agree clause by clause:
the heavy event and the heavy slopes and the horizontal sets by the reflection of the heavy objects (at `x = 0`, `H 0 = 0`), and the
set `Sbi(0; ω) ∩ (Hs β, Hs α)_{J'}` is the singleton `{ρ₀}` iff `Sbi(0; Hc ω) ∩ (α, β)_J` is the
singleton `{Hs ρ₀}`, since `ρ ∈ Sbi(0; ω) ↔ Hs ρ ∈ Sbi(0; Hc ω)` (`mem_bigeoSlopes_Hs_iff`), the bin
clause of `mem_openBin_Hs_iff` and `Hs` is an involution. Finally `(Hy)₁ = -y₁` turns
`∀ y ∈ S', ¬ 0 < y₁` into `∀ y' ∈ S, ¬ y'₁ < 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace TwoSidedAux

/-- Singletons correspond under an involution: if `S'` is the preimage of `S` by `Hs`, then
`S' = {ρ₀}` iff `S = {Hs ρ₀}`. -/
theorem set_eq_singleton_iff_Hs {Hs : Slope → Slope} (hHH : ∀ ρ, Hs (Hs ρ) = ρ)
    {S S' : Set Slope} (h : ∀ ρ, ρ ∈ S' ↔ Hs ρ ∈ S) (ρ₀ : Slope) :
    S' = {ρ₀} ↔ S = {Hs ρ₀} := by
  constructor
  · intro hS'
    ext ρ
    have h1 := h (Hs ρ)
    rw [hHH] at h1
    rw [← h1, hS', mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro e
      rw [← e, hHH]
    · intro e
      rw [e, hHH]
  · intro hS
    ext ρ
    rw [h ρ, hS, mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro e
      have e' := congrArg Hs e
      rwa [hHH, hHH] at e'
    · intro e
      rw [e]

end TwoSidedAux

open TwoSidedAux in
/-- **The event identity** for the explicit
reflected data. -/
theorem Route.F464 (hF463 : Stmt.F463) : Stmt.F464 := by
  intro P _ hP μ hμ C J t₀ δ₀ γ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G J' hJ'l hJ'r Er El hEr hEl
    α β H₀
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  have hHH := Hs_Hs hHs'
  have hF := hF463 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G J' hJ'l hJ'r
  obtain ⟨rfl, rfl, rfl⟩ := reflData_eq hHv hHr hHc
  ext ω
  rw [Set.mem_preimage, hEr, hEl]
  simp only [mem_ofPred_eq]
  have hS : ∀ ρ, ρ ∈ bigeoSlopes ω 0 ∩ J'.openBin μ (Hs β) (Hs α) ↔
      Hs ρ ∈ bigeoSlopes (PartA.configMap gridHRefl ω) 0 ∩ J.openBin μ α β := fun ρ =>
    and_congr (mem_bigeoSlopes_Hs_iff hHs' ω 0 ρ) (mem_openBin_Hs_iff hsym hHs' hJ'l hJ'r α β ρ)
  refine and_congr ((hF ω 0).2.2.1 H₀) ?_
  constructor
  · rintro ⟨ρ₀, hS', hρ₀, hy⟩
    refine ⟨Hs ρ₀, (set_eq_singleton_iff_Hs hHH hS ρ₀).1 hS', ((hF ω 0).2.1 ρ₀).1 hρ₀,
      fun y' hy' hlt => ?_⟩
    have hmem : gridHRefl y' ∈ horizontalSet μ C' J' t₀ (H₀ : ℝ) 0 ρ₀ ω :=
      ((hF ω 0).2.2.2 H₀ ρ₀ _).2 (by rwa [gridHRefl_gridHRefl])
    exact hy _ hmem (by simp only [gridHRefl_apply, Prod.fst_zero] at hlt ⊢; omega)
  · rintro ⟨ρ₀', hS', hρ₀', hy⟩
    refine ⟨Hs ρ₀', (set_eq_singleton_iff_Hs hHH hS (Hs ρ₀')).2 (by rw [hHH]; exact hS'),
      ((hF ω 0).2.1 (Hs ρ₀')).2 (by rwa [hHH]), fun y hy' hlt => ?_⟩
    have hmem := ((hF ω 0).2.2.2 H₀ (Hs ρ₀') y).1 hy'
    rw [hHH] at hmem
    exact hy _ hmem (by simp only [gridHRefl_apply, Prod.fst_zero] at hlt ⊢; omega)

end AhlbergHoffman.A2.PartF
