/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartB.CornerFlux.CommonLattice
import AhlbergHoffman.Infra.RayGlue
import AhlbergHoffman.Infra.Planar.Lattice

/-!
# The profile is constant along tight edges

At a good time `t ∈ K_ρ ∩ 𝒟_ρ` the coordinate `v ↦ b_{ρ,v}(x, y)` of a tight edge
(`b_{ρ,t}(x, y) = T_ω(x, y)`) has a local maximum at the interior point `t` (domination by `T`), hence a vanishing
derivative; by additivity the derivative is the increment of the profile.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

/-- At a parameter where every positively oriented edge coordinate is differentiable, every coordinate
`r ↦ b_r(x, y)` is differentiable, for an additive family on `[0, L]`. -/
theorem differentiableAt_coordinate {B : ℝ → Cocycle} {L t : ℝ} (ht : t ∈ Ioo 0 L)
    (hadd : ∀ r ∈ Icc 0 L, Additive (B r))
    (hedge : ∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (B r) e) t) (x y : Vertex) :
    DifferentiableAt ℝ (fun r => B r x y) t := by
  have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hadj : ∀ {u v : Vertex}, grid.Adj u v → DifferentiableAt ℝ (fun r => B r u v) t := by
    intro u v huv
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edgeIndex_of_adj huv
    · exact hedge e
    · have heq : (fun r => B r (edgeHead e) e.1) =ᶠ[𝓝 t] fun r => -edgeValue (B r) e := by
        filter_upwards [hnhds] with r hr
        exact (hadd r hr).reverse _ _
      exact ((hedge e).neg).congr_of_eventuallyEq heq
  have hconn : grid.Connected := by
    rw [Glue.grid_eq_squareLattice]
    exact Planar.squareLattice_connected
  have hwalk : ∀ {u v : Vertex} (q : grid.Walk u v), DifferentiableAt ℝ (fun r => B r u v) t := by
    intro u v q
    induction q with
    | @nil w =>
      have : (fun r => B r w w) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with r hr
        exact (hadd r hr).self w
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq this
    | @cons a c d hac q ih =>
      have heq : (fun r => B r a d) =ᶠ[𝓝 t] fun r => B r a c + B r c d := by
        filter_upwards [hnhds] with r hr
        exact (hadd r hr) a c d
      exact ((hadj hac).add ih).congr_of_eventuallyEq heq
  obtain ⟨q⟩ := hconn.preconnected x y
  exact hwalk q

end VarParamAux

theorem Route.F715 (hF711 : Stmt.F711) : Stmt.F715 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF711 P hP hμ hQ hC hJ hO Ms Xint D hD] with ω h711
  intro ρ hρ t ht x y _ hT
  obtain ⟨⟨htI, hedge, -⟩, -⟩ := ht
  have hnhds : Icc 0 (D.L ω ρ) ∈ 𝓝 t := Icc_mem_nhds htI.1 htI.2
  have hadd : ∀ r ∈ Icc 0 (D.L ω ρ), Additive (D.b ω ρ r) := fun r hr => (h711 ρ hρ r hr).1
  have hdiff : ∀ v : Vertex, DifferentiableAt ℝ (fun r => D.b ω ρ r 0 v) t := fun v =>
    VarParamAux.differentiableAt_coordinate htI hadd hedge 0 v
  have hmax : IsLocalMax (fun r => D.b ω ρ r x y) t := by
    filter_upwards [hnhds] with r hr
    rw [hT]
    exact (le_abs_self _).trans ((h711 ρ hρ r hr).2.1 x y)
  have h0 := hmax.deriv_eq_zero
  have heq : (fun r => D.b ω ρ r x y) =ᶠ[𝓝 t] fun r => D.b ω ρ r 0 y - D.b ω ρ r 0 x := by
    filter_upwards [hnhds] with r hr
    have := (hadd r hr) 0 x y
    linarith only [this]
  rw [heq.deriv_eq, deriv_fun_sub (hdiff y) (hdiff x)] at h0
  change deriv (fun r => D.b ω ρ r 0 y) t = deriv (fun r => D.b ω ρ r 0 x) t
  linarith only [h0]

end AhlbergHoffman.A2.PartF
