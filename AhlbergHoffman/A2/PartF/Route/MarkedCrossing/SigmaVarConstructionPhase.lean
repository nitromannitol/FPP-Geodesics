/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph

/-!
# Phase confinement of marked rays

Handle a node and a complementary interval separately.
Tightness of the graph rays then gives the result by induction.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCrossingAux

/-- The nearest nodes bound a complementary interval when the time is not a node. -/
theorem nearest_nodes_gap {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {t : ℝ}
    (hl : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty)
    (hu : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty)
    (hnt : t ∉ varNodes C J O ω ρ) :
    tMinus C J O ω ρ t hl < t ∧ t < tPlus D C J O ω ρ t hu ∧
      Ioo (tMinus C J O ω ρ t hl) (tPlus D C J O ω ρ t hu) ⊆
        Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ := by
  have hm := tMinus_mem C J O ω ρ t hl
  have hp := tPlus_mem D C J O ω ρ t hu
  have hmt : tMinus C J O ω ρ t hl < t :=
    lt_of_le_of_ne hm.2.2 (fun h => hnt (h ▸ hm.1))
  have htp : t < tPlus D C J O ω ρ t hu :=
    lt_of_le_of_ne hp.2.1 (fun h => hnt (h.symm ▸ hp.1))
  refine ⟨hmt, htp, ?_⟩
  intro u hu'
  refine ⟨⟨hm.2.1.trans_lt hu'.1, hu'.2.trans_le hp.2.2⟩, ?_⟩
  intro huK
  by_cases hut : u ≤ t
  · exact (not_le_of_gt hu'.1) (le_tMinus C J O ω ρ t hl ⟨huK, hm.2.1.trans hu'.1.le, hut⟩)
  · exact (not_le_of_gt hu'.2) (tPlus_le D C J O ω ρ t hu ⟨huK, (le_of_not_ge hut), hu'.2.le.trans hp.2.2⟩)

end MarkedCrossingAux

theorem Route.F807 (hF747 : Stmt.F747) (hF715 : Stmt.F715) (hF716 : Stmt.F716) :
    Stmt.F807 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb _ D hD G hG
  filter_upwards [hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0,
    hF715 P hP hμ hQ hC hJ hO Ms Xb D hD,
    hF716 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω htight hnode hgap
  intro ξ hξ hsigma hl hu x
  subst ω
  have hρ := hsigma.2.1
  have ht := ξ.time_window
  have hm := tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl
  have hp := tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu
  have hminus := (htight ξ.ρ hρ _ hm.1 x).2.1.2
  have hplus := (htight ξ.ρ hρ _ hp.1 x).2.1.2
  have hsteps :
      (∀ k, Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedRay G ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) x k) ≤
        Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedRay G ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) x (k + 1))) ∧
      (∀ k, Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedRay G ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) x (k + 1)) ≤
        Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedRay G ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) x k)) := by
    by_cases htK : ξ.t ∈ varNodes C J O ξ.ω ξ.ρ
    · have hm_eq : tMinus C J O ξ.ω ξ.ρ ξ.t hl = ξ.t :=
        le_antisymm hm.2.2 (le_tMinus C J O ξ.ω ξ.ρ ξ.t hl ⟨htK, ht.1.le, le_rfl⟩)
      have hp_eq : tPlus D C J O ξ.ω ξ.ρ ξ.t hu = ξ.t :=
        le_antisymm (tPlus_le D C J O ξ.ω ξ.ρ ξ.t hu ⟨htK, le_rfl, ht.2.le⟩) hp.2.1
      constructor
      · intro k
        have he := hnode ξ.ρ hρ ξ.t ⟨hsigma.2.2, htK⟩ _ _
          (PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) ξ.ω (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) x k)
          (by simpa only [hp_eq, markedRay] using hplus.2 k)
        exact he.ge
      · intro k
        have he := hnode ξ.ρ hρ ξ.t ⟨hsigma.2.2, htK⟩ _ _
          (PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) ξ.ω (tMinus C J O ξ.ω ξ.ρ ξ.t hl) x k)
          (by simpa only [hm_eq, markedRay] using hminus.2 k)
        exact he.le
    · obtain ⟨hmt, htp, hempty⟩ := MarkedCrossingAux.nearest_nodes_gap hl hu htK
      have hg := (hgap ξ.ρ hρ _ _ (Or.inr hm.1) (Or.inr hp.1) (hmt.trans htp) hempty ξ.t
        ⟨⟨hmt, htp⟩, hsigma.2.2⟩).2
      exact ⟨fun k => (hg _ _ (PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) ξ.ω _ x k)).1 (hplus.2 k),
        fun k => (hg _ _ (PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) ξ.ω _ x k)).2 (hminus.2 k)⟩
  constructor
  · intro hs k
    induction k with
    | zero => exact hs
    | succ k ih => exact ih.trans_le (hsteps.1 k)
  · intro hs k
    induction k with
    | zero => exact hs
    | succ k ih => exact (hsteps.2 k).trans_lt ih

end AhlbergHoffman.A2.PartF
