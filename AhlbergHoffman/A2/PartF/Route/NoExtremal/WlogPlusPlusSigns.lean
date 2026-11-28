/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal

/-!
# Reduction to two positive ends

Rotation changes the arm and reflection changes the sign.
All inputs from the rest of the proof are explicit conditional hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Reduce the four arm/sign choices using rotation and reflection. -/
theorem Route.F525 (hF523 : Stmt.F523) (hF524 : Stmt.F524) : Stmt.F525 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ q₀ hq₀ τ σ hpos
  have hplus : ∀ {C : Canon} {J : Chart} {O : OneSided}
      {X : Config → Slope → ℤ → Vertex} {R : Config × Slope → Config × Slope}
      {Q₀ : Measure (Config × Slope)} {q₀ : Config × Slope → ℤ → Vertex},
      IsCanon P C → IsChart P μ Q J → IsOneSided P μ Q J C O →
      0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0) →
      IsSiteData μ C J t₀ (H₀ : ℝ) X → IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R →
      IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀ →
      IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀ →
      ∀ σ : Bool, 0 < Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧
        2 ≤ (endSetPlus O X R q₀ σ z).encard} →
      ∃ (J' : Chart) (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
        (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
        (q₀' : Config × Slope → ℤ → Vertex),
        IsChart P μ Q J' ∧ IsCanon P C' ∧ IsOneSided P μ Q J' C' O' ∧
        0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0) ∧
        IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
        IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ) Q₀' ∧
        IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀' ∧
        0 < Q₀' (palmExtTwoEnds μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀') := by
    intro C J O X R Q₀ q₀ hC hJ hO hA hX hR hQ₀ hq₀ σ hpos
    cases σ with
    | true => exact ⟨J, C, O, X, R, Q₀, q₀, hJ, hC, hO, hA, hX, hR, hQ₀, hq₀, hpos⟩
    | false =>
      obtain ⟨J', C', O', X', R', Q₀', q₀', hJ', hC', hO', hA', hX', hR', hQ₀', hq₀',
        _, _, he, _⟩ := hF524 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀
      refine ⟨J', C', O', X', R', Q₀', q₀', hJ', hC', hO', hA', hX', hR', hQ₀', hq₀', ?_⟩
      change 0 < Q₀' {z | _}
      rw [he true]
      exact hpos
  cases τ with
  | true => exact hplus hC hJ hO hA hX hR hQ₀ hq₀ σ hpos
  | false =>
    obtain ⟨C', O', X', R', Q₀', q₀', hC', hO', hA', hX', hR', hQ₀', hq₀',
      _, _, he, _⟩ := hF523 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀
    apply hplus hC' hJ hO' hA' hX' hR' hQ₀' hq₀' σ
    rw [he σ]
    exact hpos

end AhlbergHoffman.A2.PartF
