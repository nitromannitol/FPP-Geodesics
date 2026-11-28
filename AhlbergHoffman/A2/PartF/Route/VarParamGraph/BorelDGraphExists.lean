/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDArrows

/-!
# Existence of the graphs `𝒢_{ρ,u}`

The arrow field follows the first step of `G_{ρ+}(x)` at `u = 0`,
of `G_{ρ-}(x)` at `u = 𝔏_ρ`, and is the first neighbour starting a `b_{ρ,u}`-tight ray
elsewhere; the three clauses of `IsMarkedGraph` hold on the almost sure event where the one-sided
rays are genuine rays, the tight sets are nonempty and `b_{ρ,0} ≠ b_{ρ,𝔏_ρ}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

open scoped Classical in
/-- The arrow field of the graphs `𝒢_{ρ,u}`. -/
noncomputable def markedArrowField (O : OneSided) (D : MarkedVarData) : MarkedArrows :=
  fun ω ρ u x =>
    if u = 0 then stepIndex x (O.Gp ρ ω x 1)
    else if u = D.L ω ρ then stepIndex x (O.Gm ρ ω x 1)
    else PartE.firstNeighbour (tightRaysFrom ω (D.b ω ρ u) x) x

end VarParamGraphAux

theorem Route.F746 (hF712 : Stmt.F712) (hF745 : Stmt.F745) (hF219 : Stmt.F219) : Stmt.F746 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  refine ⟨VarParamGraphAux.markedArrowField O D, ?_, ?_, ?_⟩
  · filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω h219
    intro ρ hρ x
    have hr : O.Gp ρ ω x ∈ rays ω x :=
      (h219 ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 x
    have hex := VarParamGraphAux.exists_unitStep_of_mem_rays (ω := ω) (γ := O.Gp ρ ω x)
      (by rw [hr.1]; exact hr)
    rw [hr.1] at hex
    simp only [VarParamGraphAux.markedArrowField, ite_true]
    exact VarParamGraphAux.add_unitStep_stepIndex hex
  · filter_upwards [hF219 P hP hμ hQ hC hJ hO, hF712 P hP hμ hQ hC hJ hO Ms Xint D hD] with
      ω h219 h712
    intro ρ hρ x
    have hr : O.Gm ρ ω x ∈ rays ω x :=
      (h219 ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.2.1 x
    have hex := VarParamGraphAux.exists_unitStep_of_mem_rays (ω := ω) (γ := O.Gm ρ ω x)
      (by rw [hr.1]; exact hr)
    rw [hr.1] at hex
    have hL : D.L ω ρ ≠ 0 := by
      intro h0
      apply hρ.1.2.2
      rw [← (h712 ρ hρ).1, ← (h712 ρ hρ).2, h0]
    simp only [VarParamGraphAux.markedArrowField, ite_eq_right hL, ite_true]
    exact VarParamGraphAux.add_unitStep_stepIndex hex
  · filter_upwards [hF745 P hP hμ hQ hC hJ hO Ms Xint D hD] with ω h745
    intro ρ hρ u hu x
    have hu0 : u ≠ 0 := hu.2.1.ne'
    have huL : u ≠ D.L ω ρ := hu.2.2.ne
    simp only [VarParamGraphAux.markedArrowField, ite_eq_right hu0, ite_eq_right huL]
    obtain ⟨γ, hγ⟩ := h745 ρ hρ u hu.1 x
    obtain ⟨i, hi⟩ := VarParamGraphAux.exists_unitStep_of_mem_rays (ω := ω) (γ := γ) hγ.2.1
    exact VarParamGraphAux.isFirstNeighbour_firstNeighbour ⟨γ, hγ, i, hγ.1 ▸ hi⟩

end AhlbergHoffman.A2.PartF
