/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre

/-!
# Choosing a positive divergence class

The two divergence classes partition the full good set.
Conditioning on a positive class gives a probability measure whose environment
marginal is absolutely continuous with respect to the original law.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F836 (hF813 : Stmt.F813) (hF834 : Stmt.F834)
    (hF802 : Stmt.F802) : Stmt.F836 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb hpos D hD G hG M hM
  obtain ⟨_, _, hprob, _, _⟩ :=
    hF813 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hpos hD hM
  have hgood := (hF834 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM).1
  obtain ⟨henv, hweight, htotal⟩ :=
    hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  let ν := markedMeasure P μ J O Ms Xb D M
  have : IsFiniteMeasure ν := ⟨htotal.trans_lt (ENNReal.mul_lt_top (by norm_num) hweight)⟩
  have hgoodpos : 0 < ν (markedGood P μ C J O Ms Xb D G) := by
    by_contra h
    have hz : ν (markedGood P μ C J O Ms Xb D G) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    have hz' : markedPlusMeasure P μ J O Ms Xb D M (markedGood P μ C J O Ms Xb D G) = 0 :=
      cond_absolutelyContinuous hz
    have := hprob
    have hone : markedPlusMeasure P μ J O Ms Xb D M (markedGood P μ C J O Ms Xb D G) = 1 := by
      calc
        _ = markedPlusMeasure P μ J O Ms Xb D M univ := measure_congr (by
          filter_upwards [hgood] with ξ hξ
          exact propext (iff_of_true hξ (mem_univ ξ)))
        _ = 1 := measure_univ
    exact zero_ne_one (hz'.symm.trans hone)
  have hpartition : markedGood P μ C J O Ms Xb D G =
      markedSplit P μ C J O Ms Xb D G true ∪ markedSplit P μ C J O Ms Xb D G false := by
    ext ξ
    simp only [markedSplit, Bool.false_eq_true, ite_true, ite_false, markedSplitMinus,
      mem_union, Set.mem_sdiff]
    constructor
    · intro h
      by_cases hp : ξ ∈ markedSplitPlus P μ C J O Ms Xb D G
      · exact Or.inl hp
      · exact Or.inr ⟨h, hp⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hex : ∃ ι : Bool, 0 < ν (markedSplit P μ C J O Ms Xb D G ι) := by
    by_contra h
    have hz : ∀ ι : Bool, ν (markedSplit P μ C J O Ms Xb D G ι) = 0 := by
      intro ι
      exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => h ⟨ι, hp⟩))
    rw [hpartition, measure_union_null (hz true) (hz false)] at hgoodpos
    exact (lt_irrefl 0) hgoodpos
  obtain ⟨ι, hι⟩ := hex
  refine ⟨ι, hι, cond_isProbabilityMeasure hι.ne', ?_⟩
  have hm := MarkedCrossingAux.measurable_marked_env D
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hzero
  rw [Measure.map_apply hm hE]
  apply cond_absolutelyContinuous
  have hnull : Measure.map (fun ξ : MarkedState D => ξ.ω) ν E = 0 :=
    henv.absolutelyContinuous.trans (withDensity_absolutelyContinuous P _) hzero
  rwa [Measure.map_apply hm hE] at hnull

end AhlbergHoffman.A2.PartF
