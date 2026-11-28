/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.VarParamBExtend
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Metric

/-!
# The cocycles `b_{ρ,t}`: additivity, domination, Lipschitz estimate and endpoints

At a configuration where the one-sided rays coalesce,
the cut order is total and the variation function is monotone, the weighted Lipschitz estimate holds on the
values of `V_ρ` (a chain estimate), on `K_ρ` (continuity) and on `[0, 𝔏_ρ]` (affine gaps); additivity and
domination by `T` follow the same way from the Busemann functions `B_g`. The endpoints are the one-sided Busemann
functions by the endpoint values of the variation function.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

/-- The deterministic facts at a configuration `ω` and a slope `ρ` used for the variation function. -/
structure MarkedGoodAt (D : MarkedVarData) (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) :
    Prop where
  met : IsMetricConfig ω
  base : ∀ x y : Vertex, Coalesce (C.G J.rStar ω x) (C.G J.rStar ω y)
  cut_ray : C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0)
  gp : GloballyCoalescent (O.Gp ρ ω)
  gm : GloballyCoalescent (O.Gm ρ ω)
  lt : cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0)
  length : D.L ω ρ = (varLength C J O ω ρ).toReal
  nodes_sub : varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ)
  zero_mem : 0 ∈ varNodes C J O ω ρ
  length_mem : D.L ω ρ ∈ varNodes C J O ω ρ
  at_family : ∀ g (hg : g ∈ varFamily C J O ω ρ) (t : ℝ),
    t ∈ Icc 0 (D.L ω ρ) → varValue C J O ω ρ g = ENNReal.ofReal t → D.b ω ρ t = rayCocycle ω g hg.1
  cont : ∀ x y : Vertex, ContinuousOn (fun t => D.b ω ρ t x y) (varNodes C J O ω ρ)
  affine : ∀ l r : ℝ, (l = 0 ∨ l ∈ varNodes C J O ω ρ) → (r = D.L ω ρ ∨ r ∈ varNodes C J O ω ρ) → l < r →
    Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ →
    ∀ t ∈ Icc l r, ∀ x y : Vertex,
      D.b ω ρ t x y = (r - t) / (r - l) * D.b ω ρ l x y + (t - l) / (r - l) * D.b ω ρ r x y

theorem ae_markedGoodAt (hF701 : Stmt.F701) (hF702 : Stmt.F702) (hF708 : Stmt.F708) (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, MarkedGoodAt D C J O ω ρ := by
  have hs : J.rStar ∈ Q := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint, hF702 P hP hμ hQ hC hJ hO Ms Xint,
    hF708 P hP hμ hQ hC hJ hO Ms Xint D hD, ae_isMetricConfig P hP, hstar.1.2.1, hstar.1.2.2.2,
    hD.at_family, hD.continuous_on_nodes, hD.affine_on_gaps]
    with ω h701 h702 h708 hmet hEr hbase hat hcont haff
  intro ρ hρ
  obtain ⟨hGp, hGm, -⟩ := h701 ρ hρ
  obtain ⟨hlen, hsub, h0, hL, -⟩ := h708 ρ hρ
  refine ⟨hmet, hbase, ?_, hGp, hGm, (h702 ρ hρ 0).endsLE, hlen, hsub, h0, hL, hat ρ hρ, hcont ρ hρ,
    haff ρ hρ⟩
  have h := hEr 0
  rw [h.1]
  exact h

namespace MarkedGoodAt

variable {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}

theorem cutLE_Gp (h : MarkedGoodAt D C J O ω ρ) {g : Ray} (hg : g ∈ varFamily C J O ω ρ) :
    cutLE C J ω 0 (O.Gp ρ ω 0) g :=
  cutLE_Gp_of_mem_varFamily h.base h.gp h.gm h.lt hg

theorem cutLE_total (h : MarkedGoodAt D C J O ω ρ) {g g' : Ray} (hg : g ∈ varFamily C J O ω ρ)
    (hg' : g' ∈ varFamily C J O ω ρ) : cutLE C J ω 0 g g' ∨ cutLE C J ω 0 g' g := by
  rcases PartD.endsLE_or_endsLT h.met h.cut_ray hg.1 hg'.1 with H | H
  · exact Or.inl H
  · exact Or.inr H.endsLE

theorem varValues_subset_Icc (h : MarkedGoodAt D C J O ω ρ) :
    varValues C J O ω ρ ⊆ Icc 0 (D.L ω ρ) :=
  fun _ ht => h.nodes_sub (varValues_subset_varNodes C J O ω ρ ht)

theorem b_eq_cocOf (h : MarkedGoodAt D C J O ω ρ) {g : Ray} (hg : g ∈ varFamily C J O ω ρ) {t : ℝ}
    (ht : t ∈ Icc 0 (D.L ω ρ)) (hv : varValue C J O ω ρ g = ENNReal.ofReal t) :
    D.b ω ρ t = cocOf ω g := by
  rw [h.at_family g hg t ht hv, cocOf_of_mem hg.1]

/-- The weighted estimate on the values of `V_ρ`. -/
theorem cocDist_le_varValues (h : MarkedGoodAt D C J O ω ρ) :
    ∀ s ∈ varValues C J O ω ρ, ∀ t ∈ varValues C J O ω ρ,
      cocDist (D.b ω ρ s) (D.b ω ρ t) ≤ ENNReal.ofReal |t - s| := by
  have key : ∀ s ∈ varValues C J O ω ρ, ∀ t ∈ varValues C J O ω ρ,
      ∀ g₁ ∈ varFamily C J O ω ρ, varValue C J O ω ρ g₁ = ENNReal.ofReal s →
      ∀ g₂ ∈ varFamily C J O ω ρ, varValue C J O ω ρ g₂ = ENNReal.ofReal t →
      cutLE C J ω 0 g₁ g₂ → cocDist (D.b ω ρ s) (D.b ω ρ t) ≤ ENNReal.ofReal (t - s) := by
    intro s hs t ht g₁ hg₁ hv₁ g₂ hg₂ hv₂ h12
    have hadd := varValue_add_le hg₁ hg₂ (h.cutLE_Gp hg₁) h12
    rw [hv₁, hv₂, ← h.b_eq_cocOf hg₁ (h.varValues_subset_Icc hs) hv₁,
      ← h.b_eq_cocOf hg₂ (h.varValues_subset_Icc ht) hv₂] at hadd
    have := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top hadd
    rwa [← ENNReal.ofReal_sub _ hs.1] at this
  intro s hs t ht
  obtain ⟨-, g₁, hg₁, hv₁⟩ := id hs
  obtain ⟨-, g₂, hg₂, hv₂⟩ := id ht
  rcases h.cutLE_total hg₁ hg₂ with h12 | h21
  · exact (key s hs t ht g₁ hg₁ hv₁ g₂ hg₂ hv₂ h12).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self _))
  · rw [cocDist_comm]
    refine (key t ht s hs g₂ hg₂ hv₂ g₁ hg₁ hv₁ h21).trans ?_
    rw [abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem gap_subset (h : MarkedGoodAt D C J O ω ρ) {l r : ℝ} (hl : l ∈ varNodes C J O ω ρ)
    (hr : r ∈ varNodes C J O ω ρ) (hE : Ioo l r ∩ varNodes C J O ω ρ = ∅) :
    Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ := by
  intro u hu
  refine ⟨⟨(h.nodes_sub hl).1.trans_lt hu.1, hu.2.trans_le (h.nodes_sub hr).2⟩, fun hK => ?_⟩
  exact (eq_empty_iff_forall_notMem.1 hE) u ⟨hu, hK⟩

theorem affine_nodes (h : MarkedGoodAt D C J O ω ρ) : ∀ l ∈ varNodes C J O ω ρ, ∀ r ∈ varNodes C J O ω ρ,
    l < r → Ioo l r ∩ varNodes C J O ω ρ = ∅ → ∀ t ∈ Icc l r, ∀ x y : Vertex,
      D.b ω ρ t x y = (r - t) / (r - l) * D.b ω ρ l x y + (t - l) / (r - l) * D.b ω ρ r x y :=
  fun _ hl _ hr hlr hE => h.affine _ _ (Or.inr hl) (Or.inr hr) hlr (h.gap_subset hl hr hE)

/-- The weighted Lipschitz estimate on all of `[0, 𝔏_ρ]`. -/
theorem cocDist_le (h : MarkedGoodAt D C J O ω ρ) :
    ∀ s ∈ Icc 0 (D.L ω ρ), ∀ t ∈ Icc 0 (D.L ω ρ),
      cocDist (D.b ω ρ s) (D.b ω ρ t) ≤ ENNReal.ofReal |t - s| :=
  cocDist_le_on_Icc (isClosed_varNodes C J O ω ρ) h.zero_mem h.length_mem
    (varValues_subset_varNodes C J O ω ρ) (fun _ hx => hx) h.cont h.affine_nodes h.cocDist_le_varValues

/-- Additivity and domination on all of `[0, 𝔏_ρ]`. -/
theorem additive_dominated (h : MarkedGoodAt D C J O ω ρ) :
    ∀ t ∈ Icc 0 (D.L ω ρ), Additive (D.b ω ρ t) ∧ ∀ x y : Vertex,
      |D.b ω ρ t x y| ≤ (passageTime ω x y : ℝ) := by
  refine additive_dominated_on_Icc (isClosed_varNodes C J O ω ρ) h.zero_mem h.length_mem
    (varValues_subset_varNodes C J O ω ρ) (fun _ hx => hx) h.cont h.affine_nodes ?_ ?_
  · rintro t ht x y z
    obtain ⟨-, g, hg, hv⟩ := id ht
    rw [h.b_eq_cocOf hg (h.varValues_subset_Icc ht) hv, cocOf_of_mem hg.1]
    exact isCocycle_of_isBusemann (isBusemann_rayCocycle hg.1) x y z
  · rintro t ht x y
    obtain ⟨-, g, hg, hv⟩ := id ht
    rw [h.b_eq_cocOf hg (h.varValues_subset_Icc ht) hv, cocOf_of_mem hg.1]
    exact isDominated_of_isBusemann (isBusemann_rayCocycle hg.1) x y

end MarkedGoodAt

end VarParamAux

theorem Route.F711 (hF701 : Stmt.F701) (hF702 : Stmt.F702) (hF708 : Stmt.F708) : Stmt.F711 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [VarParamAux.ae_markedGoodAt hF701 hF702 hF708 P hP hμ hQ hC hJ hO Ms Xint D hD] with ω hω
  intro ρ hρ t ht
  have hg := hω ρ hρ
  obtain ⟨hadd, hdom⟩ := hg.additive_dominated t ht
  refine ⟨hadd, hdom, fun s hs e => ?_⟩
  have h1 := (VarParamAux.edge_le_cocDist (D.b ω ρ s) (D.b ω ρ t) e).trans (hg.cocDist_le s hs t ht)
  rw [← ENNReal.ofReal_mul (edgeCoeff_pos e).le, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h1
  have h2 : edgeCoeff e * |edgeValue (D.b ω ρ s) e - edgeValue (D.b ω ρ t) e| ≤ |s - t| := by
    rw [abs_sub_comm (edgeValue (D.b ω ρ s) e), abs_sub_comm s t]
    exact h1
  rw [inv_mul_eq_div, le_div_iff₀ (edgeCoeff_pos e), mul_comm]
  exact h2

end AhlbergHoffman.A2.PartF
