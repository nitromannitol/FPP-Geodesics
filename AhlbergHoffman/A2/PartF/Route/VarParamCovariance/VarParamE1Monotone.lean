/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Closure
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux

/-!
# The plus divergence set is upward closed

The four-end lower bound extends from
variation values to their closure by continuity; both terms in its minimum
diverge along the plus endpoint ray.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Upward closure of the plus divergence set within the parameter set. -/
theorem Route.F730 (hF707 : Stmt.F707) (hF621 : Stmt.F621) (hF530 : Stmt.F530)
    (hF701 : Stmt.F701) (hF208 : Stmt.F208) (hF220 : Stmt.F220) : Stmt.F730 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ.isChartArc
  have heC := hC J.rStar (hQ.1 heQ)
  have heS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ heC.1
  have hout := (OneSidedLimitsAux.reference_outside_chart heS hsep).1
  filter_upwards [hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hF621 P hP hμ hQ hC hJ hO, hF530 P hP hμ hQ hC hJ hO,
    hF701 P hP hμ hQ hC hJ hO Ms Xint, hF220 P hP hμ hQ hC hJ hO,
    heC.1.1.2.1, heC.1.1.2.2.2, heC.1.2, heC.2,
    ae_isMetricConfig P hP, hD.at_family, hD.length, hD.continuous_on_nodes]
    with ω h707 h621 h530 h701 h220 hEr hEc hEl hEb hmetric hat hlen hcont
  intro ρ hρ u hu v hv huv hd
  have hρD := h530 hρ.1
  have hJρ := hρ.1.2.1
  have hp : O.Gp ρ ω 0 ∈ rays ω 0 := ((h701 ρ hρ).2.2 0).1
  have hpb := ((h701 ρ hρ).2.2 0).2.2.1
  have href := (h621 ρ hρD.1.1.1 hJρ 0).1
  have hpe := AnchoredExcessAux.labelled_not_coalesce_reference hout hJρ
    (h220 ρ ⟨hρ.1.1, hJρ⟩ 0).1.1.2 hEl
  have hpm : ∀ y, cutLE C J ω y (O.Gp ρ ω y) (O.Gm ρ ω y) := by
    intro y
    exact (h220 ρ ⟨hρ.1.1, hJρ⟩ y).1.2 _ (h220 ρ ⟨hρ.1.1, hJρ⟩ y).2.1
  have hL : D.L ω ρ = (varLength C J O ω ρ).toReal := by
    rw [← (hlen ρ hρ).2, ENNReal.toReal_ofReal (hlen ρ hρ).1]
  have hdom (t : ℝ) (ht : t ∈ varValues C J O ω ρ) : t ∈ Icc 0 (D.L ω ρ) :=
    hL ▸ (h707 ρ hρ).2.1 (subset_closure ht)
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ varValues C J O ω ρ)
      (t : ℝ) (ht : t ∈ varValues C J O ω ρ) (hst : s < t) :
      min (O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - D.b ω ρ s 0 (O.Gp ρ ω 0 n))
        (O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - C.B J.rStar ω 0 (O.Gp ρ ω 0 n)) ≤
        O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - D.b ω ρ t 0 (O.Gp ρ ω 0 n) := by
    obtain ⟨hs0, g, hg, hvg⟩ := hs
    obtain ⟨ht0, h, hh, hvh⟩ := ht
    have hst' : varValue C J O ω ρ g < varValue C J O ω ρ h := by
      rw [hvg, hvh]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mpr hst
    rw [hat ρ hρ g hg s (hdom s ⟨hs0, g, hg, hvg⟩) hvg,
      hat ρ hρ h hh t (hdom t ⟨ht0, h, hh, hvh⟩) hvh]
    exact VarParamCovarianceAux.family_cocycle_min_bound hmetric
      (by rw [(hEr 0).1]; exact hEr 0) hEc (hEb 0) hp (h701 ρ hρ).1 hpb hpm hpe hg hh hst' n
  have hcompare (n : ℕ) := VarParamCovarianceAux.min_bound_on_closure
    (hcont ρ hρ 0 (O.Gp ρ ω 0 n)) (O.Bp ρ ω 0 (O.Gp ρ ω 0 n))
    (O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - C.B J.rStar ω 0 (O.Gp ρ ω 0 n))
    (hbound n) hu hv huv
  refine ⟨hv, tendsto_atTop.2 fun K => ?_⟩
  filter_upwards [(tendsto_atTop.1 hd.2) K, (tendsto_atTop.1 href) K] with n hn hr
  exact (le_min hn hr).trans (hcompare n)

end AhlbergHoffman.A2.PartF
