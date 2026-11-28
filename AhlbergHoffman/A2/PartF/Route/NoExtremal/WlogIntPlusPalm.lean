/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusMeasure
public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusRotation
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Half-turn transport of the Palm measure

Use the existence of the one-sided data to instantiate the hypotheses of the half-turn transport of the Palm space,
then substitute the half turn in the Palm counting formula.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- The half-turn pushforward is the Palm measure of the transported data. -/
theorem Route.F562 (hF560 : Stmt.F560) (hF217 : Stmt.F217) : Stmt.F562 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ hpos Q₀ hQ₀ ι hι C' hG hB
  obtain ⟨O, hO⟩ := hF217 P hP hμ hQ hC hJ
  let O' : OneSided := {
    Gp := fun ρ ω x n => -(O.Gnp ρ (ι ω) (-x) n)
    Gm := fun ρ ω x n => -(O.Gnm ρ (ι ω) (-x) n)
    Bp := fun ρ ω x y => O.Bnp ρ (ι ω) (-x) (-y)
    Bm := fun ρ ω x y => O.Bnm ρ (ι ω) (-x) (-y)
    Gnp := fun ρ ω x n => -(O.Gp ρ (ι ω) (-x) n)
    Gnm := fun ρ ω x n => -(O.Gm ρ (ι ω) (-x) n)
    Bnp := fun ρ ω x y => O.Bp ρ (ι ω) (-x) (-y)
    Bnm := fun ρ ω x y => O.Bm ρ (ι ω) (-x) (-y) }
  have hcov := (hF560 P hP hμ hQ hC hJ hO hc H₀ hH₀ ι hι C' hG hB O'
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).2
  have hinv := NoExtremalAux.halfTurn_involutive hι
  have hmp := NoExtremalAux.halfTurn_preserving hP hι
  let e : Config ≃ᵐ Config := MeasurableEquiv.ofInvolutive ι hinv hmp.measurable
  have hS : ∀ᵐ ω ∂P, ∀ ρ, ρ ∈ heavyBigeoSlopes μ J t₀ ω 0 ↔
      (MeasurableEquiv.refl Slope) ρ ∈ heavyBigeoSlopes μ J t₀ (e ω) 0 := by
    filter_upwards [hcov] with ω hω ρ
    dsimp only [e]
    rw [MeasurableEquiv.ofInvolutive_apply]
    simpa only [neg_zero, MeasurableEquiv.refl_apply] using
      (Set.ext_iff.mp (hω.1 0) ρ)
  have hA : ∀ᵐ ω ∂P, ω ∈ heavyEventA μ C' J t₀ (H₀ : ℝ) 0 ↔
      e ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0 := by
    filter_upwards [hcov] with ω hω
    dsimp only [e]
    rw [MeasurableEquiv.ofInvolutive_apply]
    simpa only [neg_zero] using hω.2.1 0
  obtain ⟨hmap, hmeasure⟩ := NoExtremalAux.counting_formula_map_involutions
    e hinv hmp (MeasurableEquiv.refl Slope) (fun _ => rfl) hS hA hQ₀
  exact ⟨hmap, hmeasure ▸ hpos⟩

end AhlbergHoffman.A2.PartF
