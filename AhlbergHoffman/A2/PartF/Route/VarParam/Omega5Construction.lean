/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.Omega5Extension

/-!
# Existence of the marked variation data

Choose the deterministic continuous
extensions and their affine fillings on the simultaneous full event.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F710 (hF701 : Stmt.F701) (hF707 : Stmt.F707)
    (hF208 : Stmt.F208) (hF220 : Stmt.F220) : Stmt.F710 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  let S (ω : Config) (ρ : Slope) (b : ℝ → Cocycle) : Prop :=
    (∀ g (hg : g ∈ varFamily C J O ω ρ) t, varValue C J O ω ρ g = ENNReal.ofReal t →
      0 ≤ t → b t = rayCocycle ω g hg.1) ∧
    (∀ x y, ContinuousOn (fun t => b t x y) (varNodes C J O ω ρ)) ∧
    ∀ l r, l ∈ varNodes C J O ω ρ → r ∈ varNodes C J O ω ρ → l < r →
      Ioo l r ∩ varNodes C J O ω ρ = ∅ → ∀ t ∈ Icc l r, ∀ x y,
        b t x y = (r-t)/(r-l)*b l x y + (t-l)/(r-l)*b r x y
  let b (ω : Config) (ρ : Slope) : ℝ → Cocycle := Classical.epsilon (S ω ρ)
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  have hext : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, S ω ρ (b ω ρ) := by
    filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint,
      hF707 P hP hμ hQ hC hJ hO Ms Xint, hF220 P hP hμ hQ hC hJ hO,
      hstar.1.2.1, hstar.1.2.2.2, ae_isMetricConfig P hP]
      with ω hends hnodes horder hr hc hmet
    intro ρ hρ
    have hp := horder ρ ⟨hρ.1.1, hρ.1.2.1⟩ 0
    have hb : ∀ g ∈ varFamily C J O ω ρ,
        cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0) := by
      intro g hg
      exact VarParamAux.varFamily_end_bounds (fun y => hc y 0)
        (hends ρ hρ).1 (hends ρ hρ).2.1 (hp.1.2 _ hp.2.1) hg
    have hEr : C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0) := by
      rw [(hr 0).1]
      exact hr 0
    exact Classical.epsilon_spec (VarParamAux.exists_fixed_marked_extension hmet hEr
      hb (hnodes ρ hρ))
  let D : MarkedVarData := ⟨fun ω ρ => (varLength C J O ω ρ).toReal, b⟩
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hF707 P hP hμ hQ hC hJ hO Ms Xint] with ω hn
    intro ρ hρ
    exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hn ρ hρ).1⟩
  · filter_upwards [hext] with ω hb
    intro ρ hρ g hg t ht he
    exact (hb ρ hρ).1 g hg t he ht.1
  · filter_upwards [hext] with ω hb
    intro ρ hρ x y
    exact (hb ρ hρ).2.1 x y
  · filter_upwards [hext, hF707 P hP hμ hQ hC hJ hO Ms Xint] with ω hb hn
    intro ρ hρ l r hl hr hlr hgap t ht x y
    have hlK : l ∈ varNodes C J O ω ρ := hl.elim (fun h => h.symm ▸ (hn ρ hρ).2.2.1) id
    have hrK : r ∈ varNodes C J O ω ρ := hr.elim (fun h => h.symm ▸ (hn ρ hρ).2.2.2) id
    have hempty : Ioo l r ∩ varNodes C J O ω ρ = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro s hs
      exact (hgap hs.1).2 hs.2
    exact (hb ρ hρ).2.2 l r hlK hrK hlr hempty t ht x y

end AhlbergHoffman.A2.PartF
