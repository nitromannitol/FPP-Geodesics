/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.Omega5Recovery
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.Core.Metric

/-!
# Recovery at the lower endpoint

If no interior variation value exists,
cylinder minima all have the lower endpoint cocycle. Recovery identifies
them as the same immediate successor; their prefixes determine the ray.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F752 (hF750 : Stmt.F750) (hF624 : Stmt.F624) (hF627 : Stmt.F627)
    (hF530 : Stmt.F530) (hF617 : Stmt.F617) (hF701 : Stmt.F701)
    (hF704 : Stmt.F704) (hF707 : Stmt.F707) (hF208 : Stmt.F208) : Stmt.F752 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ Xint
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  filter_upwards [hF750 P hP hμ hQ hC hJ hO Ms Xint,
    hF624 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF627 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF530 P hP hμ hQ hC hJ hO, hF617 P hP hμ hQ hC hJ hO,
    hF701 P hP hμ hQ hC hJ hO Ms Xint, hF704 P hP hμ hQ hC hJ hO Ms Xint,
    hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hstar.1.2.1, hstar.1.2.2.2, ae_isMetricConfig P hP]
    with ω hcyl hdiv hrec hsm hint hends hval hnodes hEr hEc hmet
  intro ρ hρ v q hq0 hqi hq hlin hlo hhi
  by_cases hinterior : ∃ g ∈ varFamily C J O ω ρ,
      0 < varValue C J O ω ρ g ∧ varValue C J O ω ρ g < varLength C J O ω ρ
  · exact Or.inl hinterior
  right
  have hρs := (hsm hρ.1).1.1.1
  have hρJ := hρ.1.2.1
  obtain ⟨hp, hm, hBp, hBm⟩ := (hends ρ hρ).2.2 v
  have hp0 := ((hends ρ hρ).2.2 0).1
  have hm0 := ((hends ρ hρ).2.2 0).2.1
  have hEr0 : C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0) := by
    rw [(hEr 0).1]; exact hEr 0
  have hpm : cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0) :=
    (PartD.endsLE_congr (hEc v 0) ((hends ρ hρ).1 v 0)
      ((hends ρ hρ).2.1 v 0)).1 (hlo.endsLE.trans hhi.endsLE)
  have hbounds : ∀ g ∈ varFamily C J O ω ρ,
      cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0) := by
    intro g hg
    exact VarParamAux.varFamily_end_bounds (fun y => hEc y 0)
      (hends ρ hρ).1 (hends ρ hρ).2.1 hpm hg
  have hp0' : O.Gp ρ ω 0 ∈ rays ω (O.Gp ρ ω 0 0) := by rw [hp0.1]; exact hp0
  have hm0' : O.Gm ρ ω 0 ∈ rays ω (O.Gm ρ ω 0 0) := by rw [hm0.1]; exact hm0
  have hpF := Gp_mem_varFamily (C := C) (J := J) 0 hp0'
  have hmF := Gm_mem_varFamily (C := C) (J := J) 0 hm0'
  have hfinite (g) (hg : g ∈ varFamily C J O ω ρ) : varValue C J O ω ρ g ≠ ⊤ :=
    ne_top_of_le_ne_top (hnodes ρ hρ).1 (VarParamAux.varValue_mono_upper (hbounds g hg).2)
  have hBzero (g) (hg : g ∈ varFamily C J O ω ρ) (he : varValue C J O ω ρ g = 0) :
      IsBusemann ω g (O.Bp ρ ω) := by
    have heq := VarParamAux.rayCocycle_eq_of_varValue_eq hmet hEr0 hg hpF
      (hbounds g hg).1 (hbounds _ hpF).1 (hfinite _ hpF) (he.trans (hval ρ hρ 0).1.symm)
    have heB := R418.isBusemann_unique (isBusemann_rayCocycle hp0') ((hends ρ hρ).2.2 0).2.2.1
    have hb := isBusemann_rayCocycle hg.1
    rw [heq, heB] at hb
    exact hb
  have hBtop (g) (hg : g ∈ varFamily C J O ω ρ)
      (he : varValue C J O ω ρ g = varLength C J O ω ρ) : IsBusemann ω g (O.Bm ρ ω) := by
    have heq := VarParamAux.rayCocycle_eq_of_varValue_eq hmet hEr0 hg hmF
      (hbounds g hg).1 (hbounds _ hmF).1 (hfinite _ hmF) he
    have heB := R418.isBusemann_unique (isBusemann_rayCocycle hm0') ((hends ρ hρ).2.2 0).2.2.2
    have hb := isBusemann_rayCocycle hg.1
    rw [heq, heB] at hb
    exact hb
  obtain ⟨m₀, -, hcs⟩ := hcyl ρ hρ v q hq0 hqi hq hlin hlo hhi
  have hmin : ∀ m, m₀ ≤ m → ∃ g, g ∈ PartD.cyl ω v (PartD.pathPrefix (fun n : ℕ => q n) m) ∧
      cutLT C J ω v (O.Gp ρ ω v) g ∧ IsBusemann ω g (O.Bp ρ ω) ∧
      ∀ w ∈ rays ω v, ¬ (cutLT C J ω v (O.Gp ρ ω v) w ∧ cutLT C J ω v w g) := by
    intro m hml
    obtain ⟨hadm, -, g, hg, hgm⟩ := hcs m hml
    have hgR := hgm.1.1
    have hgL := hadm.2.2.1 hgm.1
    have hstrict := VarParamAux.strict_of_mem_admissible hmet hp hm hadm (hint ρ hρ.1.1 hρJ v) hgm.1
    have hlt : varValue C J O ω ρ g < varLength C J O ω ρ := by
      apply lt_of_le_of_ne (VarParamAux.varValue_mono_upper (hbounds g hg).2)
      intro he
      have hz := VarParamAux.canonExcessMinus_eq_zero_of_isBusemann hgR hm (hBtop g hg he) hBm
      have hd := ((hdiv ρ hρs hρJ v).2 _ hadm).2 (hρ.2.2.1 v).right g hgm hgR
      exact (EReal.coe_ne_top 0) (hz.symm.trans hd)
    have he : varValue C J O ω ρ g = 0 :=
      le_antisymm (le_of_not_gt (fun h => hinterior ⟨g, hg, h, hlt⟩)) bot_le
    have hBg := hBzero g hg he
    have hz := VarParamAux.canonExcessPlus_eq_zero_of_isBusemann hgR hp hBg hBp
    have hgn := (hrec v ρ hρs hρJ (hρ.2.2.1 v).left g hgL hstrict.1 hstrict.2
      (by rw [hz]; exact EReal.coe_ne_top 0)).1
    exact ⟨g, hgm.1, hstrict.1, hBg, hgn⟩
  obtain ⟨g, hg, hgm, hBg, hgn⟩ := hmin m₀ le_rfl
  have heq : g = (fun n : ℕ => q n) := by
    apply VarParamAux.eq_of_mem_all_prefix_cylinders hq0
    intro m hml
    obtain ⟨g', hg', hgm', -, hgn'⟩ := hmin m hml
    have he := VarParamAux.eq_of_immediate_successors hmet (hEr v) hg.1 hg'.1 hgm hgm' hgn hgn'
    exact he.symm ▸ hg'
  exact heq ▸ hBg

end AhlbergHoffman.A2.PartF
