/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationEvent

/-! # Measurable extrema of cylinder intersections

Intersecting an ordered cylinder with an end interval clips its endpoints.
Both possible endpoint values and the comparison choosing between them are Borel.
-/

@[expose] public section
open MeasureTheory Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F754 (hF735 : Stmt.F735) (hF222 : Stmt.F222) (hF219 : Stmt.F219) :
    Stmt.F754 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm
  obtain ⟨E, hmE, hfE, hU, hgood, hmeas⟩ :=
    VarParamGraphAux.exists_borel_domain_with_rays hF735 hF222 hF219
      P hP hμ hQ hC hJ hO Ms Xint hXm
  refine ⟨E, hmE, hfE, hU, ?_⟩
  intro y pfx
  obtain ⟨a, b, ham, hbm, hext⟩ := VarParamGraphAux.exists_measurable_cylExtrema y pfx
  let lo : Config → Slope → Ray := fun ω ρ =>
    VarParamGraphAux.intervalLower (C.G J.rStar ω y) (O.Gp ρ ω y) (a ω)
  let hi : Config → Slope → Ray := fun ω ρ =>
    VarParamGraphAux.intervalUpper (C.G J.rStar ω y) (b ω) (O.Gm ρ ω y)
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have hωm : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hE := (hmeas y).1
  have hL := (hmeas y).2.1
  have hR := (hmeas y).2.2.1
  have hlom : Measurable (fun p : U => lo p.1.1 p.1.2) :=
    (ham.comp hωm).ite (VarParamGraphAux.measurableSet_endsLE hE hL (ham.comp hωm)) hL
  have hhim : Measurable (fun p : U => hi p.1.1 p.1.2) :=
    (hbm.comp hωm).ite (VarParamGraphAux.measurableSet_endsLE hE (hbm.comp hωm) hR) hR
  refine ⟨lo, hi, fun n => (measurable_pi_apply n).comp hlom,
    fun n => (measurable_pi_apply n).comp hhim, ?_⟩
  intro ω hω ρ hρ hn hnon
  obtain ⟨g, hg⟩ := hnon
  obtain ⟨ha, hb, hmin, hmax⟩ := hext ω (hgood ω hω).1 _ ((hgood ω hω).2 y) hn ⟨g, hg.1⟩
  have hr := (hmeas y).2.2.2 ω hω ρ hρ
  have h := VarParamGraphAux.cyl_interval_extrema (hgood ω hω).1 ((hgood ω hω).2 y)
    hr.1 hr.2 hn ha hb hmin hmax ⟨g, hg⟩
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

end AhlbergHoffman.A2.PartF
