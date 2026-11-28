/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesOrder
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.Shape.MomentsAux
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain

/-!
# The sum of the variation lengths

Distinct labels give disjoint closed intervals
of ends. Their variations sum to at most the global cyclic variation bound.
Tonelli and the edge passage-time estimate give the weighted bound.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem rays_self {ω : Config} {v : Vertex} {g : Ray} (hg : g ∈ rays ω v) : g ∈ rays ω (g 0) := by
  rw [hg.1]; exact hg

theorem sum_edgeVariation_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    [Fact (IsMetricConfig ω)] [Fact (C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))]
    (S : Set Slope)
    (hext : ∀ ρ ∈ S, O.Gp ρ ω 0 ∈ labelRays ω 0 ρ ∧ O.Gm ρ ω 0 ∈ labelRays ω 0 ρ ∧
      cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0))
    (hinterval : ∀ ρ ∈ S, labelRays ω 0 ρ = endInterval C J O ω 0 ρ) (e : EdgeIndex) :
    ∑' ρ : S, edgeVariation C J O ω ρ (O.Gm ρ ω 0) e ≤
      ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) := by
  classical
  let l (ρ : S) : EndAtCut ω (C.G J.rStar ω 0) :=
    toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (rays_self (hext ρ ρ.2).1.1))
  let u (ρ : S) : EndAtCut ω (C.G J.rStar ω 0) :=
    toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (rays_self (hext ρ ρ.2).2.1.1))
  have hlu : ∀ ρ, l ρ ≤ u ρ := fun ρ => (hext ρ ρ.2).2.2
  have hsep : ∀ a b, a ≠ b → u a < l b ∨ u b < l a := by
    intro a b hne
    by_cases hab : u a < l b
    · exact Or.inl hab
    right
    by_contra hba
    have hblau : l b ≤ u a := le_of_not_gt hab
    have halbu : l a ≤ u b := le_of_not_gt hba
    rcases le_total (l a) (l b) with hll | hll
    · have hmem : O.Gp b ω 0 ∈ labelRays ω 0 a := by
        rw [hinterval a a.2]
        exact ⟨(hext b b.2).1.1, hll, hblau⟩
      exact hne (Subtype.ext (PartA.busemannLinearTo_unique hmem.2 (hext b b.2).1.2))
    · have hmem : O.Gp a ω 0 ∈ labelRays ω 0 b := by
        rw [hinterval b b.2]
        exact ⟨(hext a a.2).1.1, hll, halbu⟩
      exact hne (Subtype.ext (PartA.busemannLinearTo_unique (hext a a.2).1.2 hmem.2))
  calc
    _ ≤ ∑' ρ : S, eVariationOn
        (fun a : EndAtCut ω (C.G J.rStar ω 0) => edgeValue (endCocycle a) e) (Icc (l ρ) (u ρ)) :=
      ENNReal.tsum_le_tsum fun ρ => edgeVariation_le_interval
        (rays_self (hext ρ ρ.2).1.1) (rays_self (hext ρ ρ.2).2.1.1) e
    _ ≤ eVariationOn (fun a : EndAtCut ω (C.G J.rStar ω 0) => edgeValue (endCocycle a) e) univ :=
      tsum_variation_le _ l u hlu hsep
    _ ≤ _ := endCocycle_variation_le e.1 (edgeHead e)

end VarParamAux

theorem Route.F705 (hF700 : Stmt.F700) (hF617 : Stmt.F617) (hF220 : Stmt.F220)
    (hF208 : Stmt.F208) : Stmt.F705 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  have hsumm := (hF700 P hP).2.2
  filter_upwards [hF617 P hP hμ hQ hC hJ hO, hF220 P hP hμ hQ hC hJ hO,
    ae_isMetricConfig P hP, hstar.1.2.1, (ae_iff.mpr hsumm)]
    with ω hinterval hext hmet hEr hsum
  let : Fact (IsMetricConfig ω) := ⟨hmet⟩
  let : Fact (C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0)) := ⟨VarParamAux.rays_self (hEr 0)⟩
  have hext' : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      O.Gp ρ ω 0 ∈ labelRays ω 0 ρ ∧ O.Gm ρ ω 0 ∈ labelRays ω 0 ρ ∧
      cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0) := by
    intro ρ hρ
    have hh := hext ρ ⟨hρ.1.1, hρ.1.2.1⟩ 0
    exact ⟨hh.1.1, hh.2.1, hh.1.2 _ hh.2.1⟩
  have hinterval' : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      labelRays ω 0 ρ = endInterval C J O ω 0 ρ :=
    fun ρ hρ => hinterval ρ hρ.1.1 hρ.1.2.1 0
  have hbound := VarParamAux.sum_edgeVariation_le (jumpSetIntPlus P μ J O Ms Xint ω) hext' hinterval'
  have hedge : ∀ e : EdgeIndex, (passageTime ω e.1 (edgeHead e) : ℝ) ≤
      if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ) := by
    intro e
    by_cases he : e.2 = 0
    · simpa only [edgeHead, ite_eq_left he] using
        (show (passageTime ω e.1 (e.1 + (1, 0)) : ℝ) ≤ (ω (hEdge e.1) : ℝ) from
          (by exact_mod_cast passageTime_le_hEdge ω e.1))
    · simpa only [edgeHead, ite_eq_right he] using
        (show (passageTime ω e.1 (e.1 + (0, 1)) : ℝ) ≤ (ω (vEdge e.1) : ℝ) from
          (by exact_mod_cast passageTime_le_vEdge ω e.1))
  have hcoeff : ∀ e : EdgeIndex, 0 ≤ edgeCoeff e := fun e => (edgeCoeff_pos e).le
  unfold varLength varValue
  rw [ENNReal.tsum_comm]
  calc
    _ = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
        ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω, edgeVariation C J O ω ρ (O.Gm ρ ω 0) e := by
      apply tsum_congr
      intro e
      exact ENNReal.tsum_mul_left
    _ ≤ ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
        ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) :=
      ENNReal.tsum_le_tsum fun e => by
        gcongr
        exact hbound e
    _ ≤ ∑' e : EdgeIndex, ENNReal.ofReal (4 * (edgeCoeff e *
        (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ)))) := by
      apply ENNReal.tsum_le_tsum
      intro e
      rw [← ENNReal.ofReal_mul (hcoeff e)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hedge e, hcoeff e]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg]
      · rw [tsum_mul_left]
      · intro e
        exact mul_nonneg (by norm_num) (mul_nonneg (hcoeff e) (by
          split_ifs <;> exact NNReal.coe_nonneg _))
      · exact hsum.mul_left 4

end AhlbergHoffman.A2.PartF
