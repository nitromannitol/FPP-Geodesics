/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# The closed variation parameter set

Monotonicity of the chain supremum
bounds every family value by the upper endpoint value at its root.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem edgeVariation_mono_upper {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hgh : cutLE C J ω 0 g h) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e ≤ edgeVariation C J O ω ρ h e := by
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le ⟨hord.1, hord.2.1, hord.2.2.trans hgh⟩ le_rfl)))

theorem varValue_mono_upper {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hgh : cutLE C J ω 0 g h) :
    varValue C J O ω ρ g ≤ varValue C J O ω ρ h :=
  ENNReal.tsum_le_tsum fun e => mul_le_mul_right (edgeVariation_mono_upper hgh e) _

end VarParamAux

theorem Route.F707 (hF704 : Stmt.F704) (hF705 : Stmt.F705)
    (hF219 : Stmt.F219) (hF208 : Stmt.F208) : Stmt.F707 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  filter_upwards [hF704 P hP hμ hQ hC hJ hO Ms Xint,
    hF705 P hP hμ hQ hC hJ hO Ms Xint,
    hF219 P hP hμ hQ hC hJ hO, hstar.1.2.2.2] with ω hv hsum hgraph hcoal
  intro ρ hρ
  have hfin : varLength C J O ω ρ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((ENNReal.le_tsum (f := fun r : jumpSetIntPlus P μ J O Ms Xint ω =>
        varLength C J O ω r) ⟨ρ, hρ⟩).trans hsum)
  have hbound : ∀ g ∈ varFamily C J O ω ρ, varValue C J O ω ρ g ≤ varLength C J O ω ρ := by
    intro g hg
    rcases hg.2 with ⟨y, rfl | rfl⟩ | ⟨y, p, -, -, -, hext⟩
    · rw [(hv ρ hρ y).1]; exact bot_le
    · rw [(hv ρ hρ y).2]
    · have hi : g ∈ endInterval C J O ω y ρ := by
        rcases hext with h | h
        · exact h.1.2
        · exact h.1.2
      have hle : cutLE C J ω 0 g (O.Gm ρ ω y) :=
        (PartD.endsLE_congr (hcoal y 0) ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩).1 hi.2.2
      exact (VarParamAux.varValue_mono_upper hle).trans_eq (hv ρ hρ y).2
  have hsub : varNodes C J O ω ρ ⊆ Icc 0 (varLength C J O ω ρ).toReal := by
    apply closure_minimal ?_ isClosed_Icc
    rintro t ⟨ht, g, hg, heq⟩
    refine ⟨ht, ?_⟩
    have hb := ENNReal.toReal_mono hfin (hbound g hg)
    rwa [heq, ENNReal.toReal_ofReal ht] at hb
  have hp : O.Gp ρ ω 0 ∈ rays ω 0 := (hgraph ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 0
  have hm : O.Gm ρ ω 0 ∈ rays ω 0 := (hgraph ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.2.1 0
  have hp' : O.Gp ρ ω 0 ∈ rays ω (O.Gp ρ ω 0 0) := by rw [hp.1]; exact hp
  have hm' : O.Gm ρ ω 0 ∈ rays ω (O.Gm ρ ω 0 0) := by rw [hm.1]; exact hm
  refine ⟨hfin, hsub, varValues_subset_varNodes C J O ω ρ ?_,
    varValues_subset_varNodes C J O ω ρ ?_⟩
  · exact ⟨le_rfl, O.Gp ρ ω 0, Gp_mem_varFamily 0 hp', by
      rw [(hv ρ hρ 0).1, ENNReal.ofReal_zero]⟩
  · exact ⟨ENNReal.toReal_nonneg, O.Gm ρ ω 0, Gm_mem_varFamily 0 hm', by
      rw [(hv ρ hρ 0).2, ENNReal.ofReal_toReal hfin]⟩

end AhlbergHoffman.A2.PartF
