/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstar2Measure
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Recurrence

/-!
# A positive recurrent cross-section

The bounded base sets exhaust the side set.
Poincaré recurrence for the almost everywhere measurable maps gives the
recurrent subset and recurrent returns to that subset.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F857 (hF856 : Stmt.F856) (hF855 : Stmt.F855) : Stmt.F857 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ
  let ν := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let B := markedSigmaSide P μ C J O Ms Xb D G ι σ
  obtain ⟨hprob, hmem, hS, -, -⟩ := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  let : IsProbabilityMeasure ν := hprob
  have hB : NullMeasurableSet B ν := MeasurableSet.univ.nullMeasurableSet.congr (by
    filter_upwards [hmem] with ξ hξ
    exact propext ⟨fun _ => hξ, fun _ => mem_univ _⟩)
  have hBmass : ν B = 1 := by
    calc ν B = ν univ := measure_congr (by
           filter_upwards [hmem] with ξ hξ
           exact propext ⟨fun _ => mem_univ _, fun _ => hξ⟩)
         _ = 1 := measure_univ
  have hac : ν ≪ markedMeasure P μ J O Ms Xb D M :=
    cond_absolutelyContinuous.trans cond_absolutelyContinuous
  have hy := ((hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ).1).mono_ac hac
  have hbase (r : ℕ) : NullMeasurableSet (markedBase P μ C J O Ms Xb D G ι σ r) ν :=
    hB.inter (hy.nullMeasurableSet_preimage (MeasurableSet.of_discrete
      (s := {v : Vertex | v.1.natAbs + v.2.natAbs ≤ r})))
  refine ⟨?_, fun r hr => ?_⟩
  · by_contra hn
    have hz : ∀ r : ℕ, ν (markedBase P μ C J O Ms Xb D G ι σ r) = 0 := by
      intro r
      exact nonpos_iff_eq_zero.1 (not_lt.1 fun h => hn ⟨r, h⟩)
    have hsub : B ⊆ ⋃ r : ℕ, markedBase P μ C J O Ms Xb D G ι σ r := by
      intro ξ hξ
      exact mem_iUnion.2 ⟨_, hξ, le_rfl⟩
    exact zero_ne_one ((measure_mono_null hsub (measure_iUnion_null hz)).symm.trans hBmass)
  · obtain ⟨hU, hdiff⟩ := JumpDivergeAux.nullMeasurable_recurrentPart
      hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 (hbase r)
    change ν (markedBase P μ C J O Ms Xb D G ι σ r \ markedCrossSection P μ C J O Ms Xb D G ι σ r) = 0 at hdiff
    have hsub : markedCrossSection P μ C J O Ms Xb D G ι σ r ⊆
        markedBase P μ C J O Ms Xb D G ι σ r := fun _ h => h.1
    refine ⟨hsub, hdiff, ?_, ?_⟩
    · have hle := measure_union_le (markedCrossSection P μ C J O Ms Xb D G ι σ r)
        (markedBase P μ C J O Ms Xb D G ι σ r \ markedCrossSection P μ C J O Ms Xb D G ι σ r) (μ := ν)
      rw [hdiff, add_zero] at hle
      exact hr.trans_le ((measure_mono (fun ξ hξ => by
        by_cases hu : ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ r
        · exact Or.inl hu
        · exact Or.inr ⟨hξ, hu⟩)).trans hle)
    · filter_upwards [JumpDivergeAux.ae_returns_of_map_eq hS.1 hS.2.2.1 hU,
        JumpDivergeAux.ae_returns_of_map_eq hS.2.1 hS.2.2.2 hU] with ξ hf hg hξ
      exact ⟨hf hξ, hg hξ⟩

end AhlbergHoffman.A2.PartF
