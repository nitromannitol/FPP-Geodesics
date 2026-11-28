/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.CanonicalBigeodesicSites

/-!
# Sites and inverse for the half-turned Palm data

Apply the general transport argument
with vertex negation and the half turn. The existence of the one-sided data supplies the one-sided data
required to instantiate the geometric hypothesis.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Half-turn transport of the ordered sites and the inverse. -/
theorem Route.F561 (hF560 : Stmt.F560) (hF508 : Stmt.F508) (hF509 : Stmt.F509)
    (hF217 : Stmt.F217) : Stmt.F561 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ X hX ι hι C' hG hB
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
  have hspace : ∀ᵐ ω ∂P, ∀ ρ,
      (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) ↔
        (ι ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
    filter_upwards [hcov] with ω hω ρ
    exact (hω.2.2.2 ρ).1
  have hset : ∀ᵐ ω ∂P, ∀ ρ,
      horizontalSet μ C' J t₀ (H₀ : ℝ) 0 ρ ω =
        (fun v : Vertex => -v) '' horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ (ι ω) := by
    filter_upwards [hcov] with ω hω
    exact hω.2.2.1
  have hshift : ∀ ω v, ι (latticeShift (-v) ω) = latticeShift v (ι ω) := by
    intro ω v
    rw [hι, NoExtremalAux.halfTurn_config, hι, NoExtremalAux.halfTurn_config,
      PartA.configMap_latticeShift NoExtremalAux.gridHalfTurn
        (fun x y => by simp only [NoExtremalAux.gridHalfTurn_apply, neg_add])]
    simp only [NoExtremalAux.gridHalfTurn_symm_apply, neg_neg]
  exact NoExtremalAux.exists_sites_inverse_of_symmetry hP ι id (fun v : Vertex => -v)
    (NoExtremalAux.halfTurn_preserving hP hι) (neg_zero) (fun _ => rfl)
    (fun _ => rfl) hshift hspace hset
    (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX)
    (hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX)

end AhlbergHoffman.A2.PartF
