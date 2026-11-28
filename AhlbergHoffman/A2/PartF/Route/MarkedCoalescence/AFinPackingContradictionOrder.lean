/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradictionLine
public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.PocketSides
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.Core.Metric

/-!
# Marked line sides and the cyclic order of ends

Finite intersections of noncoalescing geodesic rays
allow the planar pocket end-order criterion to be applied.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F830 (hF828 : Stmt.F828) (hF747 : Stmt.F747) : Stmt.F830 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  filter_upwards [hF828 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG,
    hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0, ae_isMetricConfig P hP]
      with ω hlines htight hmetric
  intro ξ hξ hsigma hl hu m Λ hΛ c hc hnp hnm
  subst ω
  have hp : markedRightRay C J O D G ξ m hl ∈ rays ξ.ω (markedRightRay C J O D G ξ m hl 0) :=
    (htight ξ.ρ hsigma.2.1 _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl).1
      (markedXPlus D ξ m)).2.1.2.1
  have hm : markedLeftRay C J O D G ξ m hu ∈ rays ξ.ω (markedLeftRay C J O D G ξ m hu 0) :=
    (htight ξ.ρ hsigma.2.1 _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).1
      (markedXMinus D ξ m)).2.1.2.1
  have hd := ((hlines ξ rfl hsigma hl hu).1 m m).symm
  have hadj : Planar.squareLattice.Adj (markedRightRay C J O D G ξ m hl 0)
      (markedLeftRay C J O D G ξ m hu 0) :=
    (Separation.adj_corner (markedAt D ξ m).q (markedAt D ξ m).i).symm
  have hoff := OneCornerPocketAux.eventually_off_two_rays hmetric hc hp hm hnp hnm
  have key := PartE.endsCCW_iff_eventually_pocketLineOfRays
    (Glue.isRay_planar hmetric.1 hp.2) (Glue.isRay_planar hmetric.1 hm.2)
    hadj hd (Glue.isRay_planar hmetric.1 hc.2) hoff
  constructor
  · filter_upwards [hoff] with k hk hmem
    obtain ⟨z, hz⟩ := hmem
    rw [hΛ z] at hz
    by_cases hpos : 0 ≤ z
    · rw [ite_eq_left hpos] at hz
      exact hk (Or.inr ⟨_, hz⟩)
    · rw [ite_eq_right hpos] at hz
      exact hk (Or.inl ⟨_, hz⟩)
  · rw [MarkedCoalescenceAux.line_eq_shifted_pocket hd hΛ]
    exact (eventually_congr (Eventually.of_forall fun k =>
      PartE.isLeftOf_comp_add_iff _ 1 (c k))).trans key.1.symm

end AhlbergHoffman.A2.PartF
