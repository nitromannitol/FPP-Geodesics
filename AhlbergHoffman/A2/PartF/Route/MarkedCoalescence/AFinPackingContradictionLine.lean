/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.Core.Metric

/-!
# Disjoint marked rays and proper lines

Phase confinement separates the rays; the geodesic property and the
metric event give simple lattice rays. Join them across the crossed edge.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

/-- The cell-form line is the pocket line with its index translated by one. -/
theorem line_eq_shifted_pocket {gp gm : Ray} {Λ : ℤ → Vertex}
    (hd : Disjoint (range gp) (range gm))
    (hΛ : ∀ k, Λ k = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat) :
    Λ = fun k => PartE.pocketLineOfRays gp gm (k + 1) := by
  have hne : gp 1 ≠ gm 0 := fun he => Set.disjoint_left.mp hd ⟨1, rfl⟩ ⟨0, he.symm⟩
  funext k
  rw [PartE.pocketLineOfRays_comp_succ_of_ne hne k, hΛ k]

end MarkedCoalescenceAux

theorem Route.F828 (hF807 : Stmt.F807) (hF747 : Stmt.F747) : Stmt.F828 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  filter_upwards [hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG,
    hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0, ae_isMetricConfig P hP]
      with ω hphase htight hmetric
  intro ξ hξ hsigma hl hu
  subst ω
  have hh (m : ℤ) (k : ℕ) : ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t
      (markedLeftRay C J O D G ξ m hu k) :=
    (hphase ξ rfl hsigma hl hu _).1 (profile_markedXPlus_lt_lt_markedXMinus ξ m).2 k
  have hlw (m : ℤ) (k : ℕ) : Profile (D.bAt ξ.ρ) ξ.ω ξ.t
      (markedRightRay C J O D G ξ m hl k) < ξ.s :=
    (hphase ξ rfl hsigma hl hu _).2 (profile_markedXPlus_lt_lt_markedXMinus ξ m).1 k
  have hd (m n : ℤ) : Disjoint (range (markedLeftRay C J O D G ξ m hu))
      (range (markedRightRay C J O D G ξ n hl)) := by
    rw [Set.disjoint_left]
    rintro z ⟨i, rfl⟩ ⟨j, hj⟩
    have hlo := hlw n j
    rw [hj] at hlo
    exact (hh m i).not_gt hlo
  refine ⟨hd, ?_, ?_⟩
  · intro m n hco
    obtain ⟨i, j, hij⟩ := hco
    exact Set.disjoint_left.mp (hd m n) ⟨i, rfl⟩ ⟨j, (by simpa only [add_zero] using (hij 0).symm)⟩
  · intro m Λ hΛ
    have hr := (htight ξ.ρ hsigma.2.1 _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl).1
      (markedXPlus D ξ m)).2.1.2.1
    have hlf := (htight ξ.ρ hsigma.2.1 _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).1
      (markedXMinus D ξ m)).2.1.2.1
    have hgp := Glue.isRay_planar hmetric.1 hr.2
    have hgm := Glue.isRay_planar hmetric.1 hlf.2
    have hadj : Planar.squareLattice.Adj (markedRightRay C J O D G ξ m hl 0)
        (markedLeftRay C J O D G ξ m hu 0) :=
      (Separation.adj_corner (markedAt D ξ m).q (markedAt D ξ m).i).symm
    have hline := (PartE.pocketLineOfRays_facts hgp hgm hadj (hd m m).symm).1
    have heq := MarkedCoalescenceAux.line_eq_shifted_pocket (hd m m).symm hΛ
    have hL : Planar.IsLine Planar.squareLattice Λ := by
      rw [heq]
      exact ⟨fun n => hline.adj (n + 1), fun a b he => by
        have := hline.injective he
        omega⟩
    refine ⟨hL, ?_⟩
    have ht : Tendsto Λ (cocompact ℤ) cofinite := by
      rw [cocompact_eq_cofinite]
      exact hL.injective.tendsto_cofinite
    exact Shape.tendsto_norm_toPlane_cofinite.comp ht

end AhlbergHoffman.A2.PartF
