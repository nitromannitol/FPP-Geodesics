/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.PartE.Route.DriftBox

/-!
# Finiteness of the crossing measure

Domination of each cocycle bounds a crossed edge's
level interval by twice its weight. Summing the four distinct edges of the
reference cell bounds the environment marginal by the integrable box weight.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem reference_adj (i : Fin 4) : grid.Adj (corner 0 i) (corner 0 (i + 1)) := by
  fin_cases i <;> simp [grid, SimpleGraph.fromRel_adj, corner]

def referenceEdge (i : Fin 4) : Edge := ⟨s(corner 0 i, corner 0 (i + 1)), reference_adj i⟩

theorem reference_passageTime_le (ω : Config) (i : Fin 4) :
    (passageTime ω (corner 0 i) (corner 0 (i + 1)) : ℝ) ≤ (ω (referenceEdge i) : ℝ) := by
  have h := Glue.passageTime_le ω
    (SimpleGraph.Walk.cons (reference_adj i) SimpleGraph.Walk.nil)
  rw [Glue.walkCost_cons] at h
  have h0 : walkCost ω (SimpleGraph.Walk.nil : grid.Walk (corner 0 (i + 1))
      (corner 0 (i + 1))) = 0 := by simp [walkCost]
  rw [h0, add_zero] at h
  exact_mod_cast h

theorem sum_reference_weights_le (ω : Config) :
    ∑ i : Fin 4, (ω (referenceEdge i) : ℝ) ≤ PartE.boxWeight ω 1 := by
  have he₀ : referenceEdge 0 = hEdge 0 := by apply Subtype.ext; rfl
  have he₁ : referenceEdge 1 = vEdge (1, 0) := by apply Subtype.ext; rfl
  have he₂ : referenceEdge 2 = hEdge (0, 1) := by
    apply Subtype.ext
    exact Sym2.eq_swap
  have he₃ : referenceEdge 3 = vEdge 0 := by
    apply Subtype.ext
    exact Sym2.eq_swap
  rw [Fin.sum_univ_four, he₀, he₁, he₂, he₃, show (0 : Vertex) = (0, 0) from rfl]
  have hI : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  norm_num [PartE.boxWeight, Shape.box, Finset.sum_product, hI]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem ae_level_edge_drop_le (hF101 : Stmt.F101) (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {C : Canon} (hC : IsCanon P C) {r₁ r₂ : Slope}
    (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ i : Fin 4,
      level C r₁ r₂ ω (corner 0 i) - level C r₁ r₂ ω (corner 0 (i + 1)) ≤
        2 * (ω (referenceEdge i) : ℝ) := by
  filter_upwards [hF101 P hP hC hr₁, hF101 P hP hC hr₂] with ω h₁ h₂ i
  let x := corner 0 i
  let y := corner 0 (i + 1)
  have ha₁ := h₁.1 0 x y
  have ha₂ := h₂.1 0 x y
  have hd₁ := (abs_le.mp (h₁.2.1 x y))
  have hd₂ := (abs_le.mp (h₂.2.1 x y))
  have ht := reference_passageTime_le ω i
  change C.B r₂ ω 0 x - C.B r₁ ω 0 x - (C.B r₂ ω 0 y - C.B r₁ ω 0 y) ≤ _
  linarith only [ha₁, ha₂, hd₁.2, hd₂.1, ht]

theorem crossMeasure_map_environment_le {P : Measure Config} [IsProbabilityMeasure P]
    {A : Config → Vertex → ℝ} (hA : ∀ x, AEMeasurable (fun ω => A ω x) P)
    (hd : ∀ᵐ ω ∂P, ∀ i : Fin 4,
      A ω (corner 0 i) - A ω (corner 0 (i + 1)) ≤ 2 * (ω (referenceEdge i) : ℝ)) :
    (crossMeasure A P).map (fun ξ : State => ξ.ω) ≤
      P.withDensity (fun ω => ENNReal.ofReal (4 * PartE.boxWeight ω 1)) := by
  have henv : Measurable (fun ξ : State => ξ.ω) := State.coord_measurable.fst
  have hm (i : Fin 4) : Measurable (fun ω : Config => ENNReal.ofReal (2 * (ω (referenceEdge i) : ℝ))) :=
    ((show Measurable (fun ω : Config => (ω (referenceEdge i) : ℝ)) from
      measurable_coe_nnreal_real.comp (measurable_pi_apply (referenceEdge i))).const_mul 2).ennreal_ofReal
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.map_apply henv hE, crossMeasure, ← Measure.sum_fintype, Measure.sum_apply _ (henv hE), tsum_fintype,
    withDensity_apply _ hE, ← lintegral_indicator hE]
  have hbound (i : Fin 4) :
      (((P.prod volume).restrict {p : Config × ℝ | IsCrossing A (referenceState i p)}).map
        (referenceState i)) ((fun ξ : State => ξ.ω) ⁻¹' E) ≤
      ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (2 * (ω (referenceEdge i) : ℝ))) ω ∂P := by
    rw [Measure.map_apply (measurable_referenceState i) (henv hE),
      Measure.restrict_apply ((henv hE).preimage (measurable_referenceState i)),
      Measure.prod_apply₀ (((henv hE).preimage (measurable_referenceState i)).nullMeasurableSet.inter
        (nullMeasurableSet_reference_crossing hA i))]
    refine lintegral_mono_ae ?_
    filter_upwards [hd] with ω hdω
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem hωE]
      calc volume (Prod.mk ω ⁻¹' (referenceState i ⁻¹' ((fun ξ : State => ξ.ω) ⁻¹' E) ∩
          {p : Config × ℝ | IsCrossing A (referenceState i p)}))
          ≤ volume (Ioo (A ω (corner 0 (i + 1))) (A ω (corner 0 i))) := by
            apply measure_mono
            intro s hs
            exact ⟨hs.2.2.2, hs.2.2.1⟩
        _ ≤ _ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (hdω i)
    · rw [indicator_of_notMem hωE]
      have he : Prod.mk ω ⁻¹' (referenceState i ⁻¹' ((fun ξ : State => ξ.ω) ⁻¹' E) ∩
          {p : Config × ℝ | IsCrossing A (referenceState i p)}) = ∅ := by
        ext s
        simp [referenceState, hωE]
      rw [he, measure_empty]
  refine (Finset.sum_le_sum fun i _ => hbound i).trans ?_
  rw [← lintegral_finsetSum _ fun i _ => (hm i).indicator hE]
  refine lintegral_mono fun ω => ?_
  by_cases hωE : ω ∈ E
  · simp only [indicator_of_mem hωE]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hb := sum_reference_weights_le ω
    have hw : 0 ≤ PartE.boxWeight ω 1 := (Finset.sum_nonneg fun i _ => (ω (referenceEdge i)).coe_nonneg).trans hb
    linarith only [hb, hw]
  · simp only [indicator_of_notMem hωE, Finset.sum_const_zero, le_refl]

end OneCornerCrossingAux

theorem Route.F105 (hF101 : Stmt.F101) : Stmt.F105 := by
  intro P inst hP C hC r₁ r₂ hr₁ hr₂
  have hle := OneCornerCrossingAux.crossMeasure_map_environment_le
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁ hr₂)
    (OneCornerCrossingAux.ae_level_edge_drop_le hF101 P hP hC hr₁ hr₂)
  have hW : Integrable (fun ω => 4 * PartE.boxWeight ω 1) P :=
    ((PartE.memLp_two_boxWeight_route P hP 1).integrable (by norm_num)).const_mul 4
  have hfinite : IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (4 * PartE.boxWeight ω 1))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hW.2).ne
  refine ⟨⟨?_⟩, hle⟩
  have hu := hle univ
  rw [Measure.map_apply (show Measurable (fun ξ : State => ξ.ω) from State.coord_measurable.fst) MeasurableSet.univ, preimage_univ] at hu
  exact hu.trans_lt (measure_lt_top _ _)

end AhlbergHoffman.A2.PartF
