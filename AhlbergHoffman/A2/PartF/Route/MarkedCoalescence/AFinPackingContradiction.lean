/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartE.Infra.Coalescence
public import AhlbergHoffman.A2.Core.Metric

/-!
# Packing the marked side rays

Trajectories of one arrow field which do not coalesce
are disjoint. The geodesic property of the graph rays is an input, and the metric event supplies
simplicity. Apply the finite packing bound of `PartC`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F819 (hF747 : Stmt.F747) : Stmt.F819 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb _ D hD G hG
  filter_upwards [hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0,
    ae_isMetricConfig P hP] with ω htight hmetric
  intro ξ hξ hsigma σ h N Js hbox hsep
  subst ω
  have hrep : ∃ (u : ℝ) (x : ℤ → Vertex), u ∈ varNodes C J O ξ.ω ξ.ρ ∧
      ∀ j, markedSideRay C J O D G σ ξ j h = markedRay G ξ.ω ξ.ρ u (x j) := by
    cases σ
    · exact ⟨_, markedXMinus D ξ, (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t h).1, fun _ => rfl⟩
    · exact ⟨_, markedXPlus D ξ, (tMinus_mem C J O ξ.ω ξ.ρ ξ.t h).1, fun _ => rfl⟩
  obtain ⟨u, x, hu, hrep⟩ := hrep
  have hray : ∀ j, markedSideRay C J O D G σ ξ j h ∈
      rays ξ.ω (markedSideRay C J O D G σ ξ j h 0) := by
    intro j
    rw [hrep j]
    exact (htight ξ.ρ hsigma.2.1 u hu (x j)).2.1.2.1
  have hinj : ∀ j, Function.Injective (markedSideRay C J O D G σ ξ j h) :=
    fun j => (Glue.isRay_planar hmetric.1 (hray j).2).injective
  have hdisj : ∀ j ∈ Js, ∀ j' ∈ Js, j ≠ j' →
      Disjoint (range (markedSideRay C J O D G σ ξ j h))
        (range (markedSideRay C J O D G σ ξ j' h)) := by
    intro j hj j' hj' hne
    have hn := hsep j hj j' hj' hne
    rw [hrep j, hrep j'] at hn ⊢
    exact PartE.disjoint_range_iterate_of_not_coalesce
      (nx := fun y => y + PartE.unitStep (G ξ.ω ξ.ρ u y)) hn
  let e : Js ≃ Fin Js.card := Js.equivFin
  refine PartC.le_rayPacking
    (fun i => markedSideRay C J O D G σ ξ ((e.symm i : Js) : ℤ) h)
    (fun i => ⟨hray _, hinj _, hbox _ (e.symm i).2⟩) ?_
  intro i i' hne
  exact hdisj _ (e.symm i).2 _ (e.symm i').2
    (Subtype.coe_injective.ne (e.symm.injective.ne hne))

end AhlbergHoffman.A2.PartF
