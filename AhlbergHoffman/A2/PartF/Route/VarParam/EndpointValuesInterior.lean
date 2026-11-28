/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.R418.Rayb.Cocycle

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate
public import AhlbergHoffman.A2.Core.Metric

/-!
# A bigeodesic in the open end interval

Translate the Palm witness and use the
extremal characterization of the one-sided rays and uniqueness at a root.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem endsLT_of_endsLE_of_not_coalesce {E g h : Ray}
    (hle : PartD.EndsLE E g h) (hne : ¬ Coalesce g h) : PartD.EndsLT E g h := by
  rcases hle with hc | hc | hc
  · exact (hne hc).elim
  · exact Or.inl ⟨hc, fun hh => hne (PartA.coalesce_trans hc (PartA.coalesce_symmetric hh))⟩
  · exact Or.inr hc

end VarParamAux

theorem Route.F749 (hF502 : Stmt.F502) (hF220 : Stmt.F220) : Stmt.F749 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ H₀ Ms Xint hXint
  filter_upwards [hF502 P hP hμ hQ hC hJ hO,
    hF220 P hP hμ hQ hC hJ hO, ae_isMetricConfig P hP] with ω hcov hext hmet
  intro ρ hρ
  have hρJ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  obtain ⟨z, hz⟩ := hρ.2.1
  obtain ⟨-, q, hq, hlin, hnot⟩ := hXint hz
  obtain ⟨hq0, hqi, hbi, -⟩ := mem_Qbi₀.1 hq
  let q' : ℤ → Vertex := fun i => q i + z
  have hq'0 : q' 0 = z := by dsimp [q']; rw [hq0, zero_add]
  have hq'i : Function.Injective q' := fun i j h => hqi (add_right_cancel h)
  have hbi' : IsBigeodesic ω q' := DetourCostAux.bigeodesic_translate ω z q hbi
  have hl' : BusemannLinearTo ω (fun n : ℕ => q' n) ρ :=
    PartA.fixed_busemannLinearTo_shift hlin
  have hr' : (fun n : ℕ => q' n) ∈ rays ω z := by
    rw [← hq'0]
    exact ⟨rfl, by simpa using hbi' 0⟩
  have hlabel : (fun n : ℕ => q' n) ∈ labelRays ω z ρ := ⟨hr', hl'⟩
  obtain ⟨hp, hm⟩ := hext ρ hρJ z
  have hcv := hcov z ρ hρJ 0 0
  have hnep : (fun n : ℕ => q' n) ≠ O.Gp ρ ω z := by
    intro hh
    apply hnot
    apply Or.inl
    funext n
    have he := congrFun hh n
    have hc := congrFun hcv.1 n
    simp only [zero_add] at hc
    dsimp [q'] at he
    change q (n : ℤ) = O.Gp ρ (latticeShift z ω) 0 n
    rw [hc, ← he, add_sub_cancel_right]
  have hnem : (fun n : ℕ => q' n) ≠ O.Gm ρ ω z := by
    intro hh
    apply hnot
    apply Or.inr
    funext n
    have he := congrFun hh n
    have hc := congrFun hcv.2.1 n
    simp only [zero_add] at hc
    dsimp [q'] at he
    change q (n : ℤ) = O.Gm ρ (latticeShift z ω) 0 n
    rw [hc, ← he, add_sub_cancel_right]
  refine ⟨z, q', hq'0, hq'i, hbi', hl', ?_, ?_⟩
  · apply VarParamAux.endsLT_of_endsLE_of_not_coalesce (hp.2 _ hlabel)
    intro hc
    exact hnep (eq_of_coalesce_of_mem_rays hmet hp.1.1 hr' hc).symm
  · apply VarParamAux.endsLT_of_endsLE_of_not_coalesce (hm.2 _ hlabel)
    intro hc
    exact hnem (eq_of_coalesce_of_mem_rays hmet hr' hm.1.1 hc)

end AhlbergHoffman.A2.PartF
