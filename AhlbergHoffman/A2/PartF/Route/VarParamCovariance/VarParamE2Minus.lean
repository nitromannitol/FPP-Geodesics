/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE2Order
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.Omega5

/-!
# The minus divergence set is a down-set

Strictly ordered variation values order their ends.
The four-end comparison propagates a lower bound on the minus defect;
continuity on the nodes passes it to the closure of the family values.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F731 (hF707 : Stmt.F707) (hF621 : Stmt.F621) (hF530 : Stmt.F530)
    (hF701 : Stmt.F701) (hF220 : Stmt.F220) : Stmt.F731 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  have hstar := hC _ (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))
  filter_upwards [hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hF621 P hP hμ hQ hC hJ hO, hF530 P hP hμ hQ hC hJ hO,
    hF701 P hP hμ hQ hC hJ hO Ms Xint, hF220 P hP hμ hQ hC hJ hO,
    hD.length, hD.at_family, hD.continuous_on_nodes, ae_isMetricConfig P hP,
    hstar.1.1.2.1, hstar.1.1.2.2.2, hstar.2]
    with ω h707 h621 h530 h701 h220 hL hfamily hcont hω hEr hcoal hBE
  intro ρ hρ u hu v hv huv hdiv
  have hρJ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hM := ((h701 ρ hρ).2.2 0).2.1
  have hBM := ((h701 ρ hρ).2.2 0).2.2.2
  have hlen := hL ρ hρ
  have hLreal : D.L ω ρ = (varLength C J O ω ρ).toReal := by
    have he := congrArg ENNReal.toReal hlen.2
    rwa [ENNReal.toReal_ofReal hlen.1] at he
  have hsub : varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ) := by
    rw [hLreal]
    exact (h707 ρ hρ).2.1
  have href := (h621 ρ (h530 hρ.1).1.1.1 hρJ.2 0).2
  refine ⟨hu, ?_⟩
  apply tendsto_atTop.2
  intro K
  let K' := max K 0 + 1
  have hKpos : 0 ≤ K' := by dsimp [K']; linarith only [le_max_right K 0]
  have hKK : K ≤ K' := by dsimp [K']; linarith only [le_max_left K 0]
  have hdiv' : Tendsto (fun n => O.Bm ρ ω 0 (O.Gm ρ ω 0 n) - D.b ω ρ v 0 (O.Gm ρ ω 0 n)) atTop atTop := hdiv.2
  filter_upwards [hdiv'.eventually (eventually_ge_atTop (K' + 1)),
    href.eventually (eventually_ge_atTop (K' + 1))] with n hn hnref
  have hgap : K' < O.Bm ρ ω 0 (O.Gm ρ ω 0 n) - D.b ω ρ v 0 (O.Gm ρ ω 0 n) := by linarith only [hn]
  have href' : K' < O.Bm ρ ω 0 (O.Gm ρ ω 0 n) - C.B J.rStar ω 0 (O.Gm ρ ω 0 n) := by linarith only [hnref]
  apply hKK.trans
  apply VarParamCovarianceAux.closure_defect_bound hu hv huv (hcont ρ hρ 0 (O.Gm ρ ω 0 n)) hgap
  intro s hs t ht hst hgap'
  obtain ⟨hs0, g, hg, hgval⟩ := hs
  obtain ⟨ht0, h, hh, hhval⟩ := ht
  have horder : cutLT C J ω 0 g h := by
    rcases PartD.endsLE_or_endsLT hω (AnchoredExcessAux.ray_self_mem (hEr 0)) hh.1 hg.1 with hle | hlt
    · have hb := VarParamCovarianceAux.varValue_mono_cut (O := O) (ρ := ρ) hle
      rw [hgval, hhval] at hb
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rw [ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal ht0] at hr
      exact (not_le_of_gt hst hr).elim
    · exact hlt
  have hi := VarParamCovarianceAux.family_mem_interval
    (fun x => (h220 ρ hρJ x).1.1.1) (fun x => (h220 ρ hρJ x).2.1.1)
    (fun x => (h220 ρ hρJ x).1.2 _ (h220 ρ hρJ x).2.1) hh
  have hhi : cutLE C J ω 0 h (O.Gm ρ ω 0) :=
    (PartD.endsLE_congr (hcoal (h 0) 0) ⟨0, 0, fun _ => rfl⟩ (hρ.2.2.2.2 (h 0) 0)).1 hi.2.2
  have hbs := hfamily ρ hρ g hg s (hsub (subset_closure ⟨hs0, g, hg, hgval⟩)) hgval
  have hbt := hfamily ρ hρ h hh t (hsub (subset_closure ⟨ht0, h, hh, hhval⟩)) hhval
  rw [hbs]
  rw [hbt] at hgap'
  exact VarParamCovarianceAux.defect_gt_of_order hω (AnchoredExcessAux.ray_self_mem (hEr 0))
    (AnchoredExcessAux.ray_self_mem hM) hg.1 hh.1 (hBE 0) hBM horder hhi hKpos href' hgap'

end AhlbergHoffman.A2.PartF
